import CPSLib.Stdlib.Switched
import CPSLib.Tactic.ShowHPTemplate
import Lean.Elab.ConfigEval

/-!
# `#show_hp`

`#show_hp m` prints the hybrid program of a model as imperative Lean code: the loop of
`HybridModel.program`, read from its source text (`attribute [show_hp_template]`, in
`CPSLib.Tactic.ShowHPTemplate`), so that it is the program as written and not a copy of it. Its
`h.flow k c s τ` is the flow of the model's kind written out: the right-hand side of the kind's
`flow_def` (e.g. the two branches of `SimpleEventTriggeredModel.flow_def_single` for one event, or
the choice of one region of every event of `EventTriggeredModel.flow_def`), read from its source
text in the same way, with the types of this model for the theorem's (`choose (E → Bool)` becomes
`choose (Threshold → Bool)`, and a choice from `Unit` is left out); for any other `HybridModel` it
is the model's own `flow`. The plant's domain is left out of the evolution domain where it is the
default `True`, the environment move and the reset where they are the defaults (`pure k` and the
identity), and the inner loop of interrupts where there are none. The arguments of `evolve` are
printed on lines of their own. The argument can also be a function returning a model, such as a
model with parameters.

`#show_hp (check := true) m` also parses the printed program back and elaborates it at the type of
the model's program, with an error where that fails: the printed text is Lean that type-checks.
`CPSLib/Tests/Models.lean` checks every program it prints. It does not show that the printed
program is the model's: some of the flows are equal to the model's only as sets.

By default the values of the fields are written out: `model.controller k c s time` becomes what
the model gives `controller`, applied to the loop's `k c s time` (e.g. `eventController c s`), and
`plant.dynamics k c` the plant's dynamics. The definitions these values call are not unfolded. A
field whose value cannot be read off, such as a field of a model that is a variable, stays as it
is. `#show_hp (detail := .fields) m` keeps the fields by name, which shows the loop of the model's
kind.
-/

namespace CPSLib

open Lean Meta Elab Term

/-- How much of a model `#show_hp` writes out. -/
inductive ShowHPDetail where
  /-- The fields of the model and its plant by name, e.g. `model.controller k c s time`. -/
  | fields
  /-- The values the model and its plant give their fields, e.g. `eventController c s`. -/
  | model

/-- The options of `#show_hp`. -/
structure ShowHPConfig where
  /-- How much of the model is written out. Default: `.model`. -/
  detail : ShowHPDetail := .model
  /-- Parse the printed program back and elaborate it at the type of the model's program, with an
  error where it does not: a check of the printing, for tests. Default: `false`. -/
  check : Bool := false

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

/-- The theorem whose right-hand side is the flow of a model of the given kind, written out; none
for a `HybridModel`, whose flow is its own. -/
private def ModelKind.flowDef? (kind : ModelKind) (modelType : Expr) : Option Name :=
  match kind with
  | .simpleTimeTriggered => ``SimpleTimeTriggeredModel.flow_def
  | .timeTriggered => ``TimeTriggeredModel.flow_def
  | .simpleEventTriggered =>
    -- One event: inside the event region, or along and beyond its boundary.
    if (modelType.getArg! 7).isConstOf ``Unit then ``SimpleEventTriggeredModel.flow_def_single
    else ``SimpleEventTriggeredModel.flow_def
  | .eventTriggered => ``EventTriggeredModel.flow_def
  | .triggered => ``TriggeredModel.flow_def
  | .hybrid => none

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

/-- The structures of a model and its plant, whose fields `#show_hp` writes out by default. -/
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

/-- Syntax without its source positions, to be printed anew. -/
private partial def stripInfo : Syntax → Syntax
  | .node _ kind args => .node .none kind (args.map stripInfo)
  | .atom _ val => .atom .none val
  | .ident _ _ name _ => (mkIdent name).raw
  | .missing => .missing

/-- Replace every identifier by the one `rename` gives its name. -/
private partial def renameIdents {m : Type → Type} [Monad m] (rename : Name → m Name) :
    Syntax → m Syntax
  | .node info kind args => return .node info kind (← args.mapM (renameIdents rename))
  | stx@(.ident _ _ name _) =>
    -- The anonymous identifiers of parentheses carry no name.
    if name.isAnonymous then return stx else return (mkIdent (← rename name)).raw
  | stx => return stx

/-- The source text of a declaration marked `show_hp_template`, parsed, without its positions. -/
private def templateSource (decl : Name) : MetaM Syntax := do
  let env ← getEnv
  let some text := showHPTemplate? env decl
    | throwError "no source text for `{decl}`: it is not marked `show_hp_template`"
  match Parser.runParserCategory env `command text with
  | .ok stx => return stripInfo stx
  | .error msg => throwError "could not parse the source text of `{decl}`: {msg}"

/-- The `do` block of `HybridModel.program`, from its source text, with the names of its model and
configuration parameters. -/
private def programTemplate : MetaM (Syntax × Name × Name) := do
  let decl := ``HybridModel.program
  let some body := (← templateSource decl).find? (·.isOfKind ``Lean.Parser.Term.do)
    | throwError "the source text of `{decl}` has no `do` block"
  forallTelescope (← getConstInfo decl).type fun params _ => do
    let named (head : Name) : MetaM Name := do
      for p in params do
        if (← inferType p).isAppOf head then return (← p.fvarId!.getDecl).userName
      throwError "`{decl}` has no parameter of type `{head}`"
    return (body, ← named ``HybridModel, ← named ``Config)

/-- The flow of a model of type `modelType`, from the source text of the theorem `decl` that writes
it out (`m.flow k c s τ = …`): the right-hand side, the names of the theorem's `m k c s τ`, and the
values its other parameters, such as the type of the events, take for this model, by name. -/
private def flowTemplate (decl : Name) (modelType : Expr) :
    MetaM (Syntax × Array Name × Array (Name × Expr)) := do
  let some eq := (← templateSource decl).find? (·.isOfKind ``«term_=_»)
    | throwError "the source text of `{decl}` states no equation"
  let type := (← getConstInfo decl).type
  let names := type.getForallBinderNames.toArray
  let (params, _, _) ← forallMetaTelescopeReducing type
  let some j ← params.findIdxM? fun p => return (← inferType p).getAppFn == modelType.getAppFn
    | throwError "`{decl}` has no parameter of type `{modelType.getAppFn}`"
  unless ← isDefEq (← inferType params[j]!) modelType do
    throwError "`{decl}` is not about a model of type `{modelType}`"
  let values ← (names.zip params).filterMapM fun (name, p) => do
    let value ← instantiateMVars p
    return if value.hasMVar then none else some (name, value)
  return (eq[2], names.extract j (j + 5), values)

/-- The variable and the type of a `do` item `let v ← choose T`, where `choose` names
`CPSLib.choose`. -/
private def choice? (choose : Name) (item : Syntax) : Option (Name × Syntax) :=
  match (⟨item[0]⟩ : TSyntax `doElem) with
  | `(doElem| let $v:ident ← $rhs:term) =>
    if rhs.raw.isOfKind ``Lean.Parser.Term.app && rhs.raw[0].getId == choose &&
        rhs.raw[1].getNumArgs == 1 then some (v.getId, rhs.raw[1][0])
    else none
  | _ => none

/-- The variable of a `do` item `let v ← choose T`. -/
private def choiceVariable? (choose : Name) (item : Syntax) : Option Name :=
  (choice? choose item).map (·.1)

/-- In every `do` sequence, the type of every `let v ← choose T` as `resolve` gives it; where it
gives none, the type is `Unit`: the item is left out, and `v` is `()` in the items after it. -/
private partial def resolveChoices (choose : Name) (resolve : Syntax → MetaM (Option Syntax)) :
    Syntax → MetaM Syntax
  | .node info kind args => do
    let args ← args.mapM (resolveChoices choose resolve)
    if kind != ``Lean.Parser.Term.doSeqIndent then return .node info kind args
    let unit ← `(())
    let mut items : Array Syntax := #[]
    let mut units : Array Name := #[]
    for item in args[0]!.getArgs do
      let item := item.rewriteBottomUp fun stx =>
        if stx.isIdent && units.contains stx.getId then unit.raw else stx
      match choice? choose item with
      | some (v, type) =>
        match ← resolve type with
        | none => units := units.push v
        | some type => items := items.push (← `(Lean.Parser.Term.doSeqItem|
            let $(mkIdent v):ident ← $(mkIdent choose):ident $(⟨type⟩))).raw
      | none => items := items.push item
    return .node info kind #[mkNullNode items]
  | stx => return stx

/-- A term in parentheses without them, and a `do` block of one term as that term. -/
private def unwrapTerm (stx : Syntax) : Syntax :=
  let stx := if stx.isOfKind ``Lean.Parser.Term.paren then stx[1] else stx
  if !stx.isOfKind ``Lean.Parser.Term.do || !stx[1].isOfKind ``Lean.Parser.Term.doSeqIndent then
    stx else
  match stx[1][0].getArgs with
  | #[item] => if item[0].isOfKind ``Lean.Parser.Term.doExpr then item[0][0] else stx
  | _ => stx

/-- Run `k` with the given values as local definitions, by name. -/
private def withValues {α : Type} (values : List (Name × Expr)) (k : TermElabM α) :
    TermElabM α :=
  match values with
  | [] => k
  | (name, value) :: rest => do
    withLetDecl name (← inferType value) value fun _ => withValues rest k

/-- Every conjunction `a ∧ b` whose `b` names one of `names` as `a`. -/
private def dropConjuncts (names : List Name) (stx : Syntax) : Syntax :=
  stx.rewriteBottomUp fun stx =>
    let reads := (stx[2].find? fun s => s.isIdent && names.contains s.getId).isSome
    if stx.isOfKind ``«term_∧_» && reads then stx[0] else stx

/-- Whether `stx` names one of `names` outside the `do` sequences nested in it. -/
private partial def mentionsDirectly (names : List Name) : Syntax → Bool
  | .node _ kind args =>
    kind != ``Lean.Parser.Term.doSeqIndent && args.any (mentionsDirectly names)
  | .ident _ _ name _ => names.contains name
  | _ => false

/-- The `do` sequences nested in `stx`, outside any sequence nested in it. -/
private partial def nestedDoSeqs : Syntax → Array Syntax
  | stx@(.node _ kind args) =>
    if kind == ``Lean.Parser.Term.doSeqIndent then #[stx] else args.flatMap nestedDoSeqs
  | _ => #[]

/-- Leave out of every `do` sequence the items that read one of `skips`, fields that do nothing by
default (such as an environment move `pure k`), and the items, such as a loop, with a nested
sequence that reads one of `aborts`, fields that abort by default (the interrupts): a loop whose
body aborts runs zero times. Then leave out every `let v ← choose T` whose variable no later item
reads. -/
private partial def filterDoItems (skips aborts : List Name) (choose : Name) : Syntax → Syntax
  | .node info kind args =>
    if kind != ``Lean.Parser.Term.doSeqIndent then
      .node info kind (args.map (filterDoItems skips aborts choose)) else
    let aborting (item : Syntax) := (nestedDoSeqs item).any fun seq =>
      seq[0].getArgs.any (mentionsDirectly aborts)
    let items := args[0]!.getArgs.filter (fun item =>
        !mentionsDirectly skips item && !aborting item)
      |>.map (filterDoItems skips aborts choose)
    let reads (v : Name) (item : Syntax) :=
      (item.find? fun stx => stx.isIdent && stx.getId.getRoot == v).isSome
    let items := items.mapIdx (fun i item => (i, item)) |>.filterMap fun (i, item) =>
      match choiceVariable? choose item with
      | some v => if (items.extract (i + 1)).any (reads v) then some item else none
      | none => some item
    .node info kind #[mkNullNode items]
  | stx => stx

/-- The arguments of `evolve` as `#show_hp` prints them, each on its own line. -/
@[run_parser_attribute_hooks] private def evolveArgs : Parser.Parser :=
  Parser.Term.namedArgument >> Parser.ppLine >> Parser.Term.namedArgument >> Parser.ppLine >>
    Parser.termParser Parser.argPrec

/-- Syntax that is only printed, never parsed: its category has no other parsers. -/
declare_syntax_cat showHPDisplay

/-- A call `evolve (ode := o) (domain := p) x` as `#show_hp` prints it, each argument on its own
line. -/
syntax (name := evolveDisplay) ident ppSpace evolveArgs : showHPDisplay

/-- Every call of `evolve` with its ODE and domain named, printed with each argument on its own
line. -/
private def layOutEvolve (evolve : Name) (stx : Syntax) : Syntax :=
  stx.rewriteBottomUp fun stx =>
    if !stx.isOfKind ``Lean.Parser.Term.app || stx[0].getId != evolve then stx else
    match stx[1].getArgs with
    | #[ode, domain, x] =>
      if ode.isOfKind ``Lean.Parser.Term.namedArgument &&
          domain.isOfKind ``Lean.Parser.Term.namedArgument then
        .node .none ``evolveDisplay #[stx[0], ode, domain, x]
      else stx
    | _ => stx

/-- Elaborate `term` at type `expected?`, with the errors it logs returned rather than logged, and
an error it throws among them. -/
private def elabCollectingErrors (term : Syntax) (expected? : Option Expr) :
    TermElabM (Option Expr × Array MessageData) := do
  let saved ← Core.getMessageLog
  Core.resetMessageLog
  let value? ← try
      withoutErrToSorry do
        let value ← elabTerm term expected?
        synthesizeSyntheticMVarsNoPostponing
        let value ← instantiateMVars value
        if let some expected := expected? then
          unless ← isDefEq (← inferType value) expected do
            throwError "it has type{indentExpr (← inferType value)}"
        return some value
    catch ex => logException ex; pure none
  let errors := (← Core.getMessageLog).toList.filter (·.severity matches .error) |>.map (·.data)
  Core.setMessageLog saved
  return (value?, errors.toArray)

/-- Whether `term` on its own elaborates to `value`, with nothing left to infer. Where it does not,
such as a plant with an implicit argument only its model's type fixes, `#show_hp` gives its type. -/
private def standsAlone (term : Term) (value : Expr) : TermElabM Bool := do
  let (some e, #[]) ← elabCollectingErrors (displayTerm term) none | return false
  return !e.hasMVar && (← withoutModifyingState (isDefEq e value))

/-- Parse `text`, a printed program, back and elaborate it at type `expected`; an error at `ref`
where it does not parse, does not elaborate, or leaves a hole. -/
private def checkPrinted (ref : Syntax) (text : String) (expected : Expr) : TermElabM Unit := do
  let stx ← match Parser.runParserCategory (← getEnv) `term text with
    | .ok stx => pure (stripInfo stx)
    | .error msg => throwErrorAt ref "the printed program does not parse: {msg}"
  let (value?, errors) ← withRef ref (elabCollectingErrors stx expected)
  let failed := m!"the printed program does not elaborate:{indentD (.joinSep errors.toList "\n")}"
  let some value := value? | throwErrorAt ref failed
  unless errors.isEmpty do throwErrorAt ref failed
  if value.hasSorry then
    throwErrorAt ref "the printed program elaborates only with `sorry`"
  let holes ← getMVars value
  unless holes.isEmpty do
    let types ← holes.mapM fun hole => return m!"{Expr.mvar hole} : {← hole.getType}"
    throwErrorAt ref
      "the printed program elaborates only with holes:{indentD (.joinSep types.toList "\n")}"

/-- Print the hybrid program of a model as imperative Lean code, with the values of the fields of
the model and its plant written out. The argument can also be a function returning a model. With
`(detail := .fields)` the fields are kept by name.
-/
elab "#show_hp " cfg:Lean.Parser.Tactic.optConfig input:term : command => do
  let config ← elabShowHPConfig cfg
  Command.runTermElabM fun _ => do
  let model ← instantiateMVars (← elabTermAndSynthesize input none)
  let (template, templateModel, templateConfig) ← programTemplate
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
    let (k, c, s, time, τ, i) := (fresh `k, fresh `c, fresh `s, fresh `time, fresh `τ, fresh `i)
    let (e, regionOf) := (fresh `e, fresh `regionOf)
    let choose := mkIdent (← unresolveNameGlobalAvoidingLocals ``CPSLib.choose)
    let evolve ← unresolveNameGlobalAvoidingLocals ``CPSLib.evolve
    let flowSource? ← (kind.flowDef? modelType).mapM fun decl => do
      return (decl, ← flowTemplate decl modelType)
    -- With a single index (`Unit`) the choice is left out and the index is `()`.
    let singleIndex := kind matches .triggered && modelType.appArg!.isConstOf ``Unit
    -- The variables the fields are read at, to write the fields out.
    let real := Lean.mkConst ``Real
    let mut locals : Array (Name × Expr) := #[(`model, modelType), (`plant, ← inferType plant),
      (k.getId, K), (c.getId, C), (s.getId, S), (time.getId, real), (τ.getId, real)]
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
            let term ← withOptions displayOptions (PrettyPrinter.delab value)
            -- The dynamics is the ODE of `evolve`, which takes any type: where its value alone
            -- does not fix its type, the type is given.
            let readsDynamics := reference.raw.isOfKind ``Lean.Parser.Term.app &&
              reference.raw[0].getId == `plant.dynamics
            if readsDynamics && !(← standsAlone term value) then
              let type ← withOptions displayOptions (PrettyPrinter.delab (← inferType value))
              return some (← `(($term : $type)))
            return some term
          catch _ => return none
        let some value := value? | folded.set true; return reference
        return value
      let xName := x.raw.getId
      -- A template is read with its own parameters renamed as `fixed` says, a global named as it
      -- resolves here, and any other variable primed where a parameter of the model has its name.
      let rename (ns : Name) (fixed : List (Name × Name)) (name : Name) : MetaM Name := do
        let root := name.getRoot
        if let some new := fixed.lookup root then return name.replacePrefix root new
        let globals := (ResolveName.resolveGlobalName (← getEnv) (← getOptions) ns [] name).filter
          (·.2.isEmpty)
        if let (global, _) :: _ := globals then return ← unresolveNameGlobalAvoidingLocals global
        return name.replacePrefix root (freshName (`x :: avoid) root)
      -- Whether `stx` reads a field of the model or its plant (`model.f`, `plant.f`), applied or
      -- not.
      let readsField (stx : Syntax) : Bool :=
        let fn := if stx.isOfKind ``Lean.Parser.Term.app then stx[0] else stx
        fn.isIdent && [`model, `plant].contains fn.getId.getPrefix
      -- Every field of the model and its plant, written out where `config.detail` asks for it.
      let fill (stx : Syntax) (flow? : Option Syntax) : MetaM Syntax := stx.replaceM fun stx => do
        if stx.isOfKind ``Lean.Parser.Term.typeAscription && readsField stx[1] then
          return some (← field ⟨stx⟩)
        unless readsField stx do return none
        if let some flow := flow? then
          if stx[0].getId == `model.flow &&
              stx[1].getArgs.map (·.getId) == #[k, c, s, τ].map (·.getId) then
            return some flow
        return some (← field ⟨stx⟩)
      -- The flow: the right-hand side of the kind's `flow_def`, with this model's types for the
      -- theorem's (a choice from `Unit` is left out), and without the plant's domain where it is
      -- `True`. A `HybridModel` has its own flow.
      let flow ← match flowSource? with
        | none => field (← `(model.flow $k $c $s $τ))
        | some (decl, rhs, binders, values) => do
          let ownNames := values.toList.map fun (name, value) =>
            (name, if value == plant then `plant else name)
          let fixed := (binders.toList.zip [`model, k.getId, c.getId, s.getId, τ.getId]) ++ ownNames
          let rhs ← renameIdents (rename decl.getPrefix fixed) rhs
          let resolve (type : Syntax) : MetaM (Option Syntax) := do
            let value? ← Term.TermElabM.run' do
              try
                withValues values.toList do
                  let value ← instantiateMVars (← Term.elabType type)
                  return some (← Core.betaReduce (← zetaReduce value))
              catch _ => return none
            let some value := value? | return some type
            if value.isConstOf ``Unit then return none
            return some (← withOptions displayOptions (PrettyPrinter.delab value))
          let rhs ← resolveChoices choose.getId resolve rhs
          let rhs := if showDomain then rhs else dropConjuncts [`plant.domain] rhs
          pure ⟨← fill (unwrapTerm rhs) none⟩
      -- The loop is the `do` block of `HybridModel.program` as written, with `model` for its model
      -- and the display's configuration for its own.
      let loop ← renameIdents
        (rename ``HybridModel [(templateModel, `model), (templateConfig, xName)]) template
      -- The environment move and the reset are left out where they are the defaults, and so is
      -- the loop of interrupts, with the choice of how many there are.
      let skips := (if showEnvironment then [] else [`model.environment]) ++
        (if showReset then [] else [`model.reset])
      let aborts := if showInterrupt then [] else [`model.interrupt]
      let loop := filterDoItems skips aborts choose.getId loop
      let loop ← fill loop flow
      let `(do $items*) := (⟨loop⟩ : Term)
        | throwError "the source text of `HybridModel.program` is not a `do` sequence"
      -- The model and its plant are named only where a field of them is shown.
      -- The model and its plant, each with its type where its term alone does not fix it.
      let named (name : Ident) (term : Term) (value : Expr) :
          MetaM (TSyntax ``Parser.Term.doSeqItem) := do
        if ← Term.TermElabM.run' (standsAlone term value) then
          `(Lean.Parser.Term.doSeqItem| let $name:ident := $term)
        else
          let type ← withOptions displayOptions (PrettyPrinter.delab (← inferType value))
          `(Lean.Parser.Term.doSeqItem| let $name:ident : $type := $term)
      let header := #[← named (mkIdent `model) modelTerm model,
        ← named (mkIdent `plant) plantTerm plant]
      let lines := if config.detail matches .fields || (← folded.get) then header else #[]
      let program ← `(fun $binders* => do $(lines ++ items)*)
      return ⟨layOutEvolve evolve (displayTerm program)⟩
    logInfoAt input (MessageData.ofFormat code)
    if config.check then
      -- The type of the model's program, as a function of the parameters.
      let expected ← withLocalDeclD `x (← mkAppM ``Config #[K, C, S]) fun x => do
        let hybrid ← kind.parents.foldlM (fun e proj => mkAppM proj #[e]) model
        mkForallFVars (params.push x)
          (← inferType (← mkAppM ``HybridModel.program #[hybrid, x]))
      checkPrinted input (toString code) expected

end CPSLib
