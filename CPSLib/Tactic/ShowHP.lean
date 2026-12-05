import CPSLib.Stdlib.Switched

/-!
# `#show_hp`

`#show_hp m` prints the hybrid program of a model as imperative Lean code: the loop of
`HybridModel.program`, with the flow of the model's kind written out: the evolution the kind fixes
by `flow_eq`, in the readable form of its `flow_def` (e.g. the two branches of a
`SimpleEventTriggeredModel` with one event, or the choice of one region of every event of an
`EventTriggeredModel`); for any other `HybridModel` it is the model's own `flow`. The plant's
domain is left out of the evolution domain where it is the default `True`, and the environment
move and the reset where they are the defaults (`pure k` and the identity). The argument can
also be a function returning a model, such as a model with parameters.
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
  | simpleTimeTriggered | timeTriggered | simpleEventTriggered | eventTriggered | triggered | hybrid

/-- The kind of a model type, with its plant and the types `K`, `S`, `C`. -/
private def modelKind? (modelType : Expr) : Option (ModelKind × Expr × Expr × Expr × Expr) :=
  let kind? :=
    if modelType.isAppOfArity ``SimpleTimeTriggeredModel 7 then some ModelKind.simpleTimeTriggered
    else if modelType.isAppOfArity ``TimeTriggeredModel 7 then some ModelKind.timeTriggered
    else if modelType.isAppOfArity ``SimpleEventTriggeredModel 9 then
      some ModelKind.simpleEventTriggered
    else if modelType.isAppOfArity ``EventTriggeredModel 10 then
      some ModelKind.eventTriggered
    else if modelType.isAppOfArity ``TriggeredModel 8 then some ModelKind.triggered
    else if modelType.isAppOfArity ``HybridModel 5 then some ModelKind.hybrid
    else none
  kind?.map fun kind =>
    let plant := match kind with
      | .eventTriggered | .triggered => modelType.appFn!.appArg!
      | .simpleEventTriggered => modelType.getArg! 6
      | _ => modelType.appArg!
    (kind, plant, modelType.getArg! 0, modelType.getArg! 1, modelType.getArg! 2)

/-- The parent projections from a model of the given kind to its `HybridModel`. -/
private def ModelKind.parents : ModelKind → List Name
  | .simpleTimeTriggered => [``SimpleTimeTriggeredModel.toTimeTriggeredModel,
      ``TimeTriggeredModel.toTriggeredModel, ``TriggeredModel.toHybridModel]
  | .timeTriggered => [``TimeTriggeredModel.toTriggeredModel,
      ``TriggeredModel.toHybridModel]
  | .simpleEventTriggered => [``SimpleEventTriggeredModel.toEventTriggeredModel,
      ``EventTriggeredModel.toTriggeredModel, ``TriggeredModel.toHybridModel]
  | .eventTriggered => [``EventTriggeredModel.toTriggeredModel,
      ``TriggeredModel.toHybridModel]
  | .triggered => [``TriggeredModel.toHybridModel]
  | .hybrid => []

/-- The `ControlLoop` of a model of the given kind. -/
private def controlLoopOf (kind : ModelKind) (model : Expr) : MetaM Expr := do
  let hybrid ← kind.parents.foldlM (fun e proj => mkAppM proj #[e]) model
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

/-- Print the hybrid program of a model as imperative Lean code. The argument can also be a function
returning a model. -/
elab "#show_hp " input:term : command => Command.runTermElabM fun _ => do
  let model ← instantiateMVars (← elabTermAndSynthesize input none)
  forallTelescopeReducing (← inferType model) fun params modelType => do
    let some (kind, plant, K, S, C) := modelKind? modelType
      | throwErrorAt input
          "expected a model (a HybridModel or one of its kinds), got {modelType}"
    let model := (mkAppN model params).headBeta
    let loop ← controlLoopOf kind model
    let showEnvironment := !(← isDefault (← mkAppM ``ControlLoop.environment #[loop])
      (← `(fun k _ => (pure k : SetM _))))
    let showReset := !(← isDefault (← mkAppM ``ControlLoop.reset #[loop])
      (← `(fun _ _ s => s)))
    -- The plant's domain is shown only where it is not `True`.
    let showDomain := !(← isDefault (← mkAppM ``Plant.domain #[plant]) (← `(fun _ _ => True)))
    let avoid ← params.toList.mapM fun p => return (← p.fvarId!.getDecl).userName
    let fresh (base : Name) : Ident := mkIdent (freshName (`x :: avoid) base)
    let (k, c, s, s', t, d, n, i) :=
      (fresh `k, fresh `c, fresh `s, fresh `s', fresh `t, fresh `d, fresh `n, fresh `i)
    let (e, regionOf, inside) := (fresh `e, fresh `regionOf, fresh `inside)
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
      -- The evolution domain: the kind's own condition and, unless it is `True`, the domain.
      let evolutionDomain (part : Term) (readsClock : Bool) : MetaM Term := do
        let body ← if showDomain then `($part ∧ plant.domain $k $s) else pure part
        if readsClock then `(fun ($s, $d) => $body) else `(fun ($s, _) => $body)
      let evolveIn (domain : Term) : MetaM Term :=
        `($evolve:ident (ode := (plant.dynamics $k $c, $timeODE)) (domain := $domain) ($s, 0))
      -- With a single index (`Unit`) the choice is left out and the index is `()`.
      let singleIndex := kind matches .triggered && modelType.appArg!.isConstOf ``Unit
      let index : Term ← if singleIndex then `(()) else pure i
      let chooseIndex (flow : Term) : MetaM Term := do
        if singleIndex then return flow
        let indexType ← withOptions displayOptions (PrettyPrinter.delab modelType.appArg!)
        `(do
            let $i:ident ← $choose:term $indexType
            $flow:term)
      let flow ← match kind with
        | .simpleTimeTriggered =>
          evolveIn (← evolutionDomain (← `($d ≤ (model.period : ℝ))) true)
        | .timeTriggered =>
          evolveIn (← evolutionDomain (← `(model.timeConstraint $k $c $d)) true)
        | .simpleEventTriggered => do
          let events := modelType.getArg! 7
          if events.isConstOf ``Unit then
            -- One event: inside the event region, or along and beyond its boundary.
            let inside ← evolveIn (← evolutionDomain (← `(model.events () $k $s)) false)
            let beyond ← evolveIn (← evolutionDomain (← `(model.beyond () $k $s)) false)
            `($inside <|> $beyond)
          else
            -- One side of every event: inside its event region, or along and beyond it.
            let eventsType ← withOptions displayOptions (PrettyPrinter.delab events)
            let flow ← evolveIn (← evolutionDomain (← `((∀ $e:ident,
              if $inside $e then model.events $e $k $s else model.beyond $e $k $s))) false)
            `(do
                let $inside:ident ← $choose:term ($eventsType → Bool)
                $flow:term)
        | .eventTriggered => do
          -- One region of every event.
          let (events, region) := (modelType.getArg! 4, modelType.appArg!)
          let choiceType ← withLocalDeclD e.getId events fun event => do
            withOptions displayOptions (PrettyPrinter.delab
              (← mkForallFVars #[event] (mkApp region event).headBeta))
          let flow ← evolveIn (← evolutionDomain
            (← `((∀ $e:ident, model.regions $e ($regionOf $e) $k $s))) false)
          `(do
              let $regionOf:ident ← $choose:term ($choiceType)
              $flow:term)
        | .triggered =>
          chooseIndex (← evolveIn (← evolutionDomain
            (← `(model.constraints $index $k $c $s $d)) true))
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
          ($(field `context), $(field `command), $(field `state), $(field `time))
        let $n:ident ← $choose:term ℕ
        for _ in [:$n] do
          $items*
        return ⟨$k, $c, $s, $t⟩)
      return displayTerm program
    logInfoAt input (MessageData.ofFormat code)

end CPSLib
