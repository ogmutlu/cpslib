import CPSLib.Stdlib.Switched
import Lean.Elab.ConfigEval

/-!
# `#show_hp`

`#show_hp m` prints the hybrid program of a model as imperative Lean code: the loop of
`HybridModel.program`, with the flow of the model's kind written out: the evolution the kind fixes
by `flow_eq`, in the readable form of its `flow_def` (e.g. the two branches of a
`SimpleEventTriggeredModel` with one event, or the choice of one region of every event of an
`EventTriggeredModel`); for any other `HybridModel` it is the model's own `flow`. The plant's
domain is left out of the evolution domain where it is the default `True`, the environment move
and the reset where they are the defaults (`pure k` and the identity), and the inner loop of
interrupts where there are none. The argument can also be a function returning a model, such as
a model with parameters.

`#show_hp (detail := .model) m` writes out the values of the fields: `model.controller k c s t`
becomes what the model gives `controller`, applied to the loop's `k c s t` (e.g. `eventController c
s`), and `plant.dynamics k c` the plant's dynamics. The definitions these values call are not
unfolded. A field whose value cannot be read off, such as a field of a model that is a variable,
stays as it is.
-/

namespace CPSLib

open Lean Meta Elab Term

/-- How much of a model `#show_hp` writes out. -/
inductive ShowHPDetail where
  /-- The fields of the model and its plant by name, e.g. `model.controller k c s t`. -/
  | fields
  /-- The values the model and its plant give their fields, e.g. `eventController c s`. -/
  | model

/-- The options of `#show_hp`. -/
structure ShowHPConfig where
  /-- How much of the model is written out. Default: `.fields`. -/
  detail : ShowHPDetail := .fields

declare_command_config_elab elabShowHPConfig ShowHPConfig

private def displayOptions (opts : Options) : Options :=
  let opts := pp.funBinderTypes.set (pp.explicit.set (pp.notation.set opts true) false) true
  pp.motives.pi.set opts false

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

/-- The structures of a model and its plant, whose fields `(detail := .model)` writes out. -/
private def modelStructures : List Name :=
  [``Plant, ``ControlLoop, ``HybridModel, ``TriggeredModel, ``EventTriggeredModel,
    ``SimpleEventTriggeredModel, ``TimeTriggeredModel, ``SimpleTimeTriggeredModel]

/-- The projection information of `f`, if it reads a field of a model structure. -/
private def modelField? (env : Environment) (f : Expr) : Option ProjectionFunctionInfo := do
  let .const name _ := f | none
  let info ← env.getProjectionFnInfo? name
  guard (modelStructures.contains info.ctorName.getPrefix)
  return info

/-- A `match` applied to further arguments, with the arguments passed into its alternatives:
`(match e with | a => fun x => p x) y` becomes `match e with | a => p y`. -/
private def pushIntoMatch? (e : Expr) : MetaM (Option Expr) := do
  let some app ← matchMatcherApp? e | return none
  if app.remaining.isEmpty then return none
  try
    let (motive, level) ← lambdaBoundedTelescope app.motive app.discrs.size fun xs body => do
      let type ← instantiateForall body app.remaining
      return (← mkLambdaFVars xs type, ← getLevel type)
    let alts ← app.alts.mapIdxM fun j alt =>
      lambdaBoundedTelescope alt app.altNumParams[j]! fun xs body =>
        mkLambdaFVars xs (mkAppN body app.remaining).headBeta
    let matcherLevels := match app.uElimPos? with
      | some pos => app.matcherLevels.set! pos level
      | none => app.matcherLevels
    return some { app with motive, alts, matcherLevels, remaining := #[] }.toExpr
  catch _ => return none

/-- Replace every field of a model structure, read from a value that unfolds to the structure's
constructor, by the value given there. Also read fields off constructors written out (`⟨1, h⟩.1`),
beta-reduce, and pass arguments into `match`es. Nothing else is unfolded. -/
private def unfoldFields (e : Expr) : MetaM Expr := do
  let env ← getEnv
  Meta.transform e (post := fun e => do
    if e.isApp && e.getAppFn.isLambda then return .visit e.headBeta
    if let some pushed ← pushIntoMatch? e then return .visit pushed
    let .const name _ := e.getAppFn | return .done e
    let some info := env.getProjectionFnInfo? name | return .done e
    if info.fromClass then return .done e
    let args := e.getAppArgs
    let some struct := args[info.numParams]? | return .done e
    -- Only the model and its plant are unfolded to read their fields.
    let struct ← if (modelField? env e.getAppFn).isSome then whnf struct else pure struct
    unless struct.isAppOf info.ctorName do return .done e
    let some field := struct.getAppArgs[info.numParams + info.i]? | return .done e
    return .visit (mkAppN field (args.extract (info.numParams + 1))).headBeta)

/-- A name not among `avoid`, made by priming `base`. -/
private partial def freshName (avoid : List Name) (base : Name) : Name :=
  if avoid.contains base then freshName avoid (base.appendAfter "'") else base

/-- Print the hybrid program of a model as imperative Lean code. The argument can also be a function
returning a model. With `(detail := .model)` the fields of the model and its plant are written out.
-/
elab "#show_hp " cfg:Lean.Parser.Tactic.optConfig input:term : command => do
  let config ← elabShowHPConfig cfg
  Command.runTermElabM fun _ => do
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
    let showInterrupt := !(← isDefault (← mkAppM ``ControlLoop.interrupt #[loop])
      (← `(fun _ _ _ => (abort : SetM _))))
    -- The plant's domain is shown only where it is not `True`.
    let showDomain := !(← isDefault (← mkAppM ``Plant.domain #[plant]) (← `(fun _ _ => True)))
    let avoid ← params.toList.mapM fun p => return (← p.fvarId!.getDecl).userName
    let fresh (base : Name) : Ident := mkIdent (freshName (`x :: avoid) base)
    let (k, c, s, t, d, n, m, i) :=
      (fresh `k, fresh `c, fresh `s, fresh `t, fresh `d, fresh `n, fresh `m, fresh `i)
    let (e, regionOf, inside) := (fresh `e, fresh `regionOf, fresh `inside)
    let choose := mkIdent (← unresolveNameGlobalAvoidingLocals ``CPSLib.choose)
    let evolve := mkIdent (← unresolveNameGlobalAvoidingLocals ``CPSLib.evolve)
    let timeODE := mkIdent (← unresolveNameGlobalAvoidingLocals ``CPSLib.timeODE)
    -- With a single index (`Unit`) the choice is left out and the index is `()`.
    let singleIndex := kind matches .triggered && modelType.appArg!.isConstOf ``Unit
    -- The variables the fields are read at, to write the fields out.
    let real := Lean.mkConst ``Real
    let mut locals : Array (Name × Expr) := #[(`model, modelType), (`plant, ← inferType plant),
      (k.getId, K), (c.getId, C), (s.getId, S), (t.getId, real), (d.getId, real)]
    match kind with
    | .simpleEventTriggered => locals := locals.push (e.getId, modelType.getArg! 7)
    | .eventTriggered =>
      let (events, region) := (modelType.getArg! 4, modelType.appArg!)
      let regionOfType ← withLocalDeclD e.getId events fun event =>
        mkForallFVars #[event] (mkApp region event).headBeta
      locals := locals ++ #[(e.getId, events), (regionOf.getId, regionOfType)]
    | .triggered => unless singleIndex do locals := locals.push (i.getId, modelType.appArg!)
    | _ => pure ()
    let folded ← IO.mkRef false
    let display ← withLocalDeclD `x (← mkAppM ``Config #[K, C, S]) fun x => do
      let plantAndConfig ← mkAppM ``Prod.mk #[plant, x]
      mkLambdaFVars (params.push x) (← mkAppM ``Prod.mk #[model, plantAndConfig])
    let code ← PrettyPrinter.ppUsing display fun expr => do
      let term ← withOptions displayOptions (PrettyPrinter.delab expr)
      let `(fun $binders* => ($modelTerm, $plantTerm, $x)) := term
        | throwError "could not render the model and its program arguments"
      withLocalDeclsDND locals fun vars => do
      -- A field of the model or its plant, written out where `config.detail` asks for it.
      let field (reference : Term) : MetaM Term := do
        if config.detail matches .fields then return reference
        let value? ← Term.TermElabM.run' do
          try
            let read ← instantiateMVars
              (← Term.elabTermAndSynthesize (displayTerm reference) none)
            let value ← unfoldFields (read.replaceFVars #[vars[0]!, vars[1]!] #[model, plant])
            if (value.find? (modelField? (← getEnv) ·.getAppFn |>.isSome)).isSome then
              return none
            return some (← withOptions displayOptions (PrettyPrinter.delab value))
          catch _ => return none
        let some value := value? | folded.set true; return reference
        return value
      let xName := x.raw.getId
      let configField (name : Name) : Ident := mkIdent (xName ++ name)
      -- The evolution domain: the kind's own condition and, unless it is `True`, the domain.
      let evolutionDomain (part : Term) (readsClock : Bool) : MetaM Term := do
        let body ← if showDomain then `($part ∧ $(← field (← `(plant.domain $k $s))))
          else pure part
        if readsClock then `(fun ($s, $d) => $body) else `(fun ($s, _) => $body)
      let evolveIn (domain : Term) : MetaM Term := do
        let dynamics ← field (← `(plant.dynamics $k $c))
        `($evolve:ident (ode := ($dynamics, $timeODE)) (domain := $domain) ($s, $d))
      let index : Term ← if singleIndex then `(()) else pure i
      let chooseIndex (flow : Term) : MetaM Term := do
        if singleIndex then return flow
        let indexType ← withOptions displayOptions (PrettyPrinter.delab modelType.appArg!)
        `(do
            let $i:ident ← $choose:term $indexType
            $flow:term)
      let flow ← match kind with
        | .simpleTimeTriggered =>
          evolveIn (← evolutionDomain (← `($d ≤ $(← field (← `((model.period : ℝ)))))) true)
        | .timeTriggered =>
          evolveIn (← evolutionDomain (← field (← `(model.timeConstraint $k $c $d))) true)
        | .simpleEventTriggered => do
          let events := modelType.getArg! 7
          if events.isConstOf ``Unit then
            -- One event: inside the event region, or along and beyond its boundary.
            let inside ← evolveIn (← evolutionDomain (← field (← `(model.events () $k $s))) false)
            let beyond ← evolveIn (← evolutionDomain (← field (← `(model.beyond () $k $s))) false)
            `($inside <|> $beyond)
          else
            -- One side of every event: inside its event region, or along and beyond it.
            let eventsType ← withOptions displayOptions (PrettyPrinter.delab events)
            let (eventRegion, beyond) :=
              (← field (← `(model.events $e $k $s)), ← field (← `(model.beyond $e $k $s)))
            let flow ← evolveIn (← evolutionDomain (← `((∀ $e:ident,
              if $inside $e then $eventRegion else $beyond))) false)
            `(do
                let $inside:ident ← $choose:term ($eventsType → Bool)
                $flow:term)
        | .eventTriggered => do
          -- One region of every event.
          let (events, region) := (modelType.getArg! 4, modelType.appArg!)
          let choiceType ← withLocalDeclD e.getId events fun event => do
            withOptions displayOptions (PrettyPrinter.delab
              (← mkForallFVars #[event] (mkApp region event).headBeta))
          let flow ← evolveIn (← evolutionDomain (← `((∀ $e:ident,
            $(← field (← `(model.regions $e ($regionOf $e) $k $s)))))) false)
          `(do
              let $regionOf:ident ← $choose:term ($choiceType)
              $flow:term)
        | .triggered =>
          chooseIndex (← evolveIn (← evolutionDomain
            (← field (← `(model.constraints $index $k $c $s $d))) true))
        | .hybrid => field (← `(model.flow $k $c $s $d))
      let mut body : Array (TSyntax `doElem) := #[]
      if showEnvironment then
        let environment ← field (← `(model.environment $k $s))
        body := body.push (← `(doElem| $k:ident ← $environment:term))
      let controller ← field (← `(model.controller $k $c $s $t))
      body := body.push (← `(doElem| $c:ident ← $controller:term))
      if showReset then
        let reset ← field (← `(model.reset $k $c $s))
        body := body.push (← `(doElem| $s:ident := $reset:term))
      body := body.push (← `(doElem| let mut $d:ident := 0))
      body := body.push (← `(doElem| ($s, $d) ← $flow:term))
      if showInterrupt then
        let interrupt ← field (← `(model.interrupt $k $c $s))
        body := body.push (← `(doElem| let $m:ident ← $choose:term ℕ))
        body := body.push (← `(doElem| for _ in [:$m] do
          $k:ident ← $interrupt:term
          ($s, $d) ← $flow:term))
      body := body.push (← `(doElem| $t:ident := $t + $d))
      let items ← body.mapM fun e => `(Lean.Parser.Term.doSeqItem| $e:doElem)
      -- The model and its plant are named only where a field of them is shown.
      let header ← `(Lean.Parser.Term.doSeqItem| let (model, plant) := ($modelTerm, $plantTerm))
      let lines := if config.detail matches .fields || (← folded.get) then #[header] else #[]
      let lines := lines ++ #[
        ← `(Lean.Parser.Term.doSeqItem| let mut ($k, $c, $s, $t) :=
          ($(configField `context), $(configField `command), $(configField `state),
            $(configField `time))),
        ← `(Lean.Parser.Term.doSeqItem| let $n:ident ← $choose:term ℕ),
        ← `(Lean.Parser.Term.doSeqItem| for _ in [:$n] do
          $items*),
        ← `(Lean.Parser.Term.doSeqItem| return ⟨$k, $c, $s, $t⟩)]
      let program ← `(fun $binders* => do $lines*)
      return displayTerm program
    logInfoAt input (MessageData.ofFormat code)

end CPSLib
