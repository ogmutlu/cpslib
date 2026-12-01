import CPSLib.Stdlib.Switched

/-!
# `#show_hp`

`#show_hp m` prints the hybrid program of a model as imperative Lean code: the loop of
`HybridModel.program`, with the flow of the model's kind written out. For a `TimedModel`, a
`MultiEventModel` or a `SwitchedModel` this is the evolution the kind fixes by `flow_eq`, and
for an `EventModel` its two branches (`EventModel.flow_def`); for any other `HybridModel` it is
the model's own `flow`. The constraint and the domain of a switched flow are left out where they
are the default `True`. The environment move and the reset are left
out when they are the defaults (`pure k` and the identity). The argument can also be a function
returning a model, such as a model with parameters.
-/

namespace CPSLib

open Lean Meta Elab Term

private def displayOptions (opts : Options) : Options :=
  pp.funBinderTypes.set (pp.explicit.set (pp.notation.set opts true) false) true

/-- Erase quotation scopes from syntax that is only used for display. -/
private def displayTerm (term : Term) : Term :=
  ⟨term.raw.rewriteBottomUp fun
    | stx@(.ident _ _ name _) => mkIdentFrom stx name.eraseMacroScopes
    | stx => stx⟩

/-- The model kinds `#show_hp` knows the flow of. -/
private inductive ModelKind where
  | timed | event | multiEvent | switched | hybrid

/-- The kind of a model type, with its plant and the types `K`, `S`, `C`. -/
private def modelKind? (modelType : Expr) : Option (ModelKind × Expr × Expr × Expr × Expr) :=
  let kind? :=
    if modelType.isAppOfArity ``TimedModel 6 then some ModelKind.timed
    else if modelType.isAppOfArity ``EventModel 7 then some ModelKind.event
    else if modelType.isAppOfArity ``MultiEventModel 8 then some ModelKind.multiEvent
    else if modelType.isAppOfArity ``SwitchedModel 7 then some ModelKind.switched
    else if modelType.isAppOfArity ``HybridModel 5 then some ModelKind.hybrid
    else none
  kind?.map fun kind =>
    let plant := match kind with
      | .multiEvent => modelType.appFn!.appArg!
      | _ => modelType.appArg!
    (kind, plant, modelType.getArg! 0, modelType.getArg! 1, modelType.getArg! 2)

/-- The `ControlLoop` of a model of the given kind. -/
private def controlLoopOf (kind : ModelKind) (model : Expr) : MetaM Expr := do
  let hybrid ← match kind with
    | .timed => mkAppM ``TimedModel.toHybridModel #[model]
    | .event => do
      let multi ← mkAppM ``EventModel.toMultiEventModel #[model]
      mkAppM ``MultiEventModel.toHybridModel #[multi]
    | .multiEvent => mkAppM ``MultiEventModel.toHybridModel #[model]
    | .switched => mkAppM ``SwitchedModel.toHybridModel #[model]
    | .hybrid => pure model
  mkAppM ``HybridModel.toControlLoop #[hybrid]

/-- Whether `value` is definitionally the elaborated `default`. -/
private def isDefault (value : Expr) (default : Term) : TermElabM Bool := do
  try
    let expected ← elabTermEnsuringType default (← inferType value)
    synthesizeSyntheticMVarsNoPostponing
    withoutModifyingState (isDefEq value expected)
  catch _ => return false

/-- A name not among `avoid`, made by priming `base`. -/
private partial def freshName (avoid : List Name) (base : Name) : Name :=
  if avoid.contains base then freshName avoid (base.appendAfter "'") else base

/-- Print the hybrid program of a `TimedModel`, `EventModel`, `MultiEventModel`,
`SwitchedModel` or `HybridModel` as imperative Lean code. The argument can also be a function
returning a model. -/
elab "#show_hp " input:term : command => Command.runTermElabM fun _ => do
  let model ← instantiateMVars (← elabTermAndSynthesize input none)
  forallTelescopeReducing (← inferType model) fun params modelType => do
    let some (kind, plant, K, S, C) := modelKind? modelType
      | throwErrorAt input
          "expected a TimedModel, EventModel, MultiEventModel, SwitchedModel or HybridModel, got \
            {modelType}"
    let model := (mkAppN model params).headBeta
    let loop ← controlLoopOf kind model
    let showEnvironment := !(← isDefault (← mkAppM ``ControlLoop.environment #[loop])
      (← `(fun k _ => (pure k : SetM _))))
    let showReset := !(← isDefault (← mkAppM ``ControlLoop.reset #[loop])
      (← `(fun _ _ s => s)))
    -- A switched flow shows the constraint and the domain only where they are not `True`.
    let (showConstraint, showDomain) ← match kind with
      | .switched => do
        let constraint ← mkAppM ``SwitchedModel.constraint #[model]
        let domain ← mkAppM ``Plant.domain #[plant]
        pure (!(← isDefault constraint (← `(fun _ _ _ _ => True))),
          !(← isDefault domain (← `(fun _ _ => True))))
      | _ => pure (false, true)
    let avoid ← params.toList.mapM fun p => return (← p.fvarId!.getDecl).userName
    let fresh (base : Name) : Ident := mkIdent (freshName (`x :: avoid) base)
    let (k, c, s, s', t, d, n, i) :=
      (fresh `k, fresh `c, fresh `s, fresh `s', fresh `t, fresh `d, fresh `n, fresh `i)
    let choose := mkIdent (← unresolveNameGlobalAvoidingLocals ``CPSLib.choose)
    let evolve := mkIdent (← unresolveNameGlobalAvoidingLocals ``CPSLib.evolve)
    let timeODE := mkIdent (← unresolveNameGlobalAvoidingLocals ``CPSLib.timeODE)
    let display ← withLocalDeclD `x (← mkAppM ``Config #[K, C, S]) fun x => do
      let plantAndConfig ← mkAppM ``Prod.mk #[plant, x]
      mkLambdaFVars (params.push x) (← mkAppM ``Prod.mk #[model, plantAndConfig])
    let code ← PrettyPrinter.ppUsing display fun expr => do
      let term ← withOptions displayOptions (PrettyPrinter.delab expr)
      let `(fun $binders* => ($modelTerm, $plantTerm, $x)) := term
        | throwError "could not render the model and its program arguments"
      let xName := x.raw.getId
      let field (name : Name) : Ident := mkIdent (xName ++ name)
      let flow ← match kind with
        | .timed =>
          `($evolve (ode := (plant.dynamics $k $c, $timeODE))
              (domain := fun ($s, $d) => $d ≤ (model.period : ℝ) ∧ plant.domain $k $s) ($s, 0))
        | .event =>
          `($evolve (ode := (plant.dynamics $k $c, $timeODE))
              (domain := fun ($s, _) => model.event $k $s ∧ plant.domain $k $s)
              ($s, 0)
            <|>
            $evolve (ode := (plant.dynamics $k $c, $timeODE))
              (domain := fun ($s, _) => model.outside $k $s ∧ plant.domain $k $s)
              ($s, 0))
        | .multiEvent => do
          let index ← withOptions displayOptions (PrettyPrinter.delab modelType.appArg!)
          `(do
              let $i:ident ← $choose:term $index
              $evolve:ident (ode := (plant.dynamics $k $c, $timeODE))
                (domain := fun ($s, _) => model.regions $i $k $s ∧ plant.domain $k $s) ($s, 0))
        | .switched => do
          let domain ← match showConstraint, showDomain with
            | true, true => `(fun ($s, $d) => model.constraint $k $c $s $d ∧ plant.domain $k $s)
            | true, false => `(fun ($s, $d) => model.constraint $k $c $s $d)
            | false, true => `(fun ($s, _) => plant.domain $k $s)
            | false, false => `(fun _ => True)
          `($evolve (ode := (plant.dynamics $k $c, $timeODE)) (domain := $domain) ($s, 0))
        | .hybrid => `(model.flow $k $c $s)
      let mut body : Array (TSyntax `doElem) := #[]
      if showEnvironment then
        body := body.push (← `(doElem| $k:ident ← model.environment $k $s))
      body := body.push (← `(doElem| $c:ident ← model.controller $k $c $s $t))
      if showReset then
        body := body.push (← `(doElem| $s:ident := model.reset $k $c $s))
      body := body.push (← `(doElem| let ($s', $d) ← $flow:term))
      body := body.push (← `(doElem| $s:ident := $s'))
      body := body.push (← `(doElem| $t:ident := $t + $d))
      let items ← body.mapM fun e => `(Lean.Parser.Term.doSeqItem| $e:doElem)
      let program ← `(fun $binders* => do
        let (model, plant) := ($modelTerm, $plantTerm)
        let mut ($k, $c, $s, $t) :=
          ($(field `mode), $(field `command), $(field `state), $(field `time))
        let $n:ident ← $choose:term ℕ
        for _ in [:$n] do
          $items*
        return ⟨$k, $c, $s, $t⟩)
      return displayTerm program
    logInfoAt input (MessageData.ofFormat code)

end CPSLib
