import CPSLib.Stdlib.Triggered

/-!
# `@[event_triggered]`, `@[time_triggered]`, `certify_event`, and `certify_timed`

Turn a readable imperative `do`-notation hybrid program into a certified
`EventModel` / `TimedModel` (for stateless loops) or `ParamEventModel` / `ParamTimedModel`
(for discrete-state update loops), plus an equality theorem connecting the user's `def` to
`.program`.

Two entry points sharing the same extraction engine:
- `@[event_triggered]` / `@[time_triggered]`: 1-line attribute shorthand when all obligations
  (`closed`, `covers`, `update_total`, `total`, `eq_program`) discharge automatically.
- `certify_event foo ... where ...` / `certify_timed foo ... where ...`: standalone commands
  with full interactive Lean Infoview support for overriding any proof obligation (`total`,
  `update_total`, `closed`, `covers`, `eq_program`) and decoupling models from proofs.

Supported loop shapes:
- State-only loops (`let mut st := st` or `let mut (x, v) := (x, v)`) returning `st` or any custom
  struct `out st`.
- Full `(st, u, t)` loops returning the accumulator or applying a pure return map.
- Discrete-state loops with accumulator `(k, st, u, t)`. Each iteration starts with
  `k ← update k st`, then chooses control and evolves using the updated `k`.

Optional arguments:
- `(plant := p)` — reuse a `Plant` or `ParamPlant` whose dynamics and domain agree with the loop.
- `(bounds := P)` — parameter bounds assumed for totality (defaults to `True`).

Generated declarations for `def foo ...`:
- `foo.model : EventModel ...` / `TimedModel ...` / `ParamEventModel ...` / `ParamTimedModel ...`
- `foo.eq_program` — equality with `.program` at the source loop's initial values.
-/

namespace CPSLib

open CPSLib.Refinement

/-- Monotonicity of `Functor.map` (`<$>`) on `SetM`, allowing refinement transfer to arbitrary
custom return structs `R`. -/
theorem map_refines {α β : Type u} (f : α → β) {m₁ m₂ : SetM α}
    (h : SetM.run m₁ ⊆ SetM.run m₂) :
    SetM.run (f <$> m₁) ⊆ SetM.run (f <$> m₂) :=
  Set.image_mono h

/-- Projecting the state from `inLoop` equals running a state-only loop directly. -/
theorem fst_map_inLoop {S U : Type} (ctrl : S → SetM U) (dyn : S → U → SetM (S × ℝ))
    (st : S) (u : U) (t : ℝ) :
    Prod.fst <$> inLoop ctrl dyn st u t = (do
      let mut st := st
      let n ← choose ℕ
      for _ in [:n] do
        let u ← ctrl st
        let (st', _) ← dyn st u
        st := st'
      return st) := by
  let stepFull (s : S × U × ℝ) : SetM (S × U × ℝ) := do
    let u' ← ctrl s.1
    let res ← dyn s.1 u'
    return (res.1, u', res.2)
  let stepState (s : S) : SetM S := do
    let u' ← ctrl s
    let res ← dyn s u'
    return res.1
  have hStep (s : S × U × ℝ) :
      Prod.fst <$> stepFull s = stepState s.1 := by
    simp only [stepFull, stepState, map_bind, map_pure]
  have hL : Prod.fst <$> inLoop ctrl dyn st u t = (do
      let n ← choose ℕ
      Prod.fst <$> ForIn.forIn [:n] (st, u, t) (fun _ s => do
        let s' ← stepFull s
        return ForInStep.yield s')) := by
    simp only [inLoop, stepFull, map_bind, bind_assoc, Prod.mk.eta, bind_pure, pure_bind]
  have hR : (do
      let mut st := st
      let n ← choose ℕ
      for _ in [:n] do
        let u ← ctrl st
        let (st', _) ← dyn st u
        st := st'
      return st) = (do
      let n ← choose ℕ
      ForIn.forIn [:n] st (fun _ s => do
        let s' ← stepState s
        return ForInStep.yield s')) := by
    simp only [stepState, bind_assoc, bind_pure, pure_bind]
  rw [hL, hR]
  simp only [map_forIn_range Prod.fst stepFull stepState hStep]

end CPSLib

namespace CPSLib.TriggeredModelAttr

open Lean Meta Elab Term
open CPSLib.Refinement

/-- Strip `let` bindings, `have` beta-redexes, metadata, and single-branch tuple `match`es. -/
private partial def stripLetsAndMatches (e : Expr) : MetaM Expr := do
  match e with
  | .mdata _ b => stripLetsAndMatches b
  | .letE _ _ v b _ => stripLetsAndMatches (b.instantiate1 v)
  | .app (.lam _ _ b _) v => stripLetsAndMatches (b.instantiate1 v)
  | .app .. =>
    if e.isAppOfArity ``Prod.casesOn 5 then
      let scrut := e.getArg! 3
      let cont := e.getArg! 4
      let p1 := Expr.proj ``Prod 0 scrut
      let p2 := Expr.proj ``Prod 1 scrut
      stripLetsAndMatches (mkApp2 cont p1 p2).headBeta
    else
      match ← reduceMatcher? e with
      | .reduced e' => stripLetsAndMatches e'
      | _ =>
        if let some mApp ← matchMatcherApp? e then
          if mApp.alts.size == 1 then
            if let some e' ← unfoldDefinition? e then
              return ← stripLetsAndMatches e'
        return e
  | _ => return e

/-- Unpack `Bind.bind ma f` after stripping lets/matches. -/
private def matchBind? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← stripLetsAndMatches e
  if e.isAppOfArity ``Bind.bind 6 then
    return some (e.getArg! 4, e.getArg! 5)
  else
    return none

/-- Unpack `ForIn.forIn range init stepFn`. -/
private def matchForIn? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let e ← stripLetsAndMatches e
  if e.isAppOfArity ``ForIn.forIn 8 then
    return some (e.getArg! 5, e.getArg! 6, e.getArg! 7)
  else
    return none

/-- Unpack `HOrElse.hOrElse a b` or `OrElse.orElse a b`. -/
private def matchOrElse? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← stripLetsAndMatches e
  if e.isAppOfArity ``HOrElse.hOrElse 6 then
    let a := e.getArg! 4
    let b := (mkApp (e.getArg! 5) (Lean.mkConst ``Unit.unit)).headBeta
    return some (a, b)
  else if e.isAppOfArity ``OrElse.orElse 4 then
    let a := e.getArg! 2
    let b := (mkApp (e.getArg! 3) (Lean.mkConst ``Unit.unit)).headBeta
    return some (a, b)
  else
    return none

/-- Unpack `CPSLib.evolve ode domain start` returning `(ode, domain, start)`. -/
private def matchEvolve? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let e ← stripLetsAndMatches e
  if e.isAppOfArity ``CPSLib.evolve 6 then
    return some (e.getArg! 3, e.getArg! 4, e.getArg! 5)
  else
    return none

/-- Flatten a right-associated `And` conjunction into a list of conjuncts. -/
private partial def flattenAnd (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then
    e.getArg! 0 :: flattenAnd (e.getArg! 1)
  else
    [e]

/-- Rebuild a right-associated `And` conjunction from a non-empty list of conjuncts. -/
private def rebuildAnd : List Expr → Expr
  | [] => Lean.mkConst ``True
  | [x] => x
  | x :: xs => mkApp2 (Lean.mkConst ``And) x (rebuildAnd xs)

/-- Split two conjunct lists into `(prefix1, prefix2, commonSuffix)` using `isDefEq`. -/
private def splitCommonSuffix (l1 l2 : List Expr) :
    MetaM (List Expr × List Expr × List Expr) := do
  let rec go (r1 r2 acc : List Expr) : MetaM (List Expr × List Expr × List Expr) := do
    match r1, r2 with
    | a :: t1, b :: t2 =>
      if ← isDefEq a b then
        go t1 t2 (a :: acc)
      else
        return (r1.reverse, r2.reverse, acc)
    | _, _ => return (r1.reverse, r2.reverse, acc)
  go l1.reverse l2.reverse []

/-- Compute the minimal subset of `xs` needed for `exprs` (closed under type dependencies). -/
private def collectNeededParams (xs : Array Expr) (exprs : Array Expr) : MetaM (Array Expr) := do
  let mut st : CollectFVars.State := {}
  for e in exprs do
    st := collectFVars st e
  let mut needed := st.fvarSet
  for x in xs.reverse do
    let fvarId := x.fvarId!
    if needed.contains fvarId then
      let ldecl ← fvarId.getDecl
      let mut stTy : CollectFVars.State := {}
      stTy := collectFVars stTy ldecl.type
      for dep in stTy.fvarSet do
        needed := needed.insert dep
  return xs.filter fun x => needed.contains x.fvarId!

/-- Unpack `ode = (dyn, timeODE)` returning `dyn`. -/
private def extractOdeDyn (ode : Expr) : MetaM Expr := do
  let ode ← whnf ode
  if ode.isAppOfArity ``Prod.mk 4 then
    let dyn := ode.getArg! 2
    let timePart := ode.getArg! 3
    if ← isDefEq timePart (Lean.mkConst ``CPSLib.Refinement.timeODE) then
      return dyn
    else
      throwError "expected second ODE component to be `timeODE`, got {timePart}"
  else
    throwError "expected product ODE `(dyn, timeODE)`, got {ode}"

/-- Elaborate an optional syntax term in the live `TermElabM` (preserving InfoTree). -/
private def elabOptTerm (stx : Syntax) (expectedType? : Option Expr := none) : TermElabM Expr := do
  let e ← elabTerm stx expectedType?
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- Elaborate a user-provided proof (preserving live Infoview) or run an automatic tactic. -/
private def proveObligation (goalType : Expr) (userProof? : Option Syntax)
    (autoTac : TSyntax `tactic) (fieldName : String) (declName : Name)
    (isEvent isAttr : Bool) : TermElabM Expr := do
  match userProof? with
  | some stx =>
    let e ← elabTermEnsuringType stx goalType
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  | none =>
    let proofStx ← `(by $autoTac:tactic)
    try
      withoutErrToSorry do
        let e ← elabTerm proofStx (some goalType)
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
    catch e =>
      let shortName := declName.getString!
      let certCmd := if isEvent then "certify_event" else "certify_timed"
      let attrName := if isEvent then "@[event_triggered]" else "@[time_triggered]"
      if isAttr then
        throwError "{attrName}: failed to prove `{fieldName}` automatically.\n\
          Goal:\n  {goalType}\n\n\
          Use `{certCmd} {shortName} ... where\n  {fieldName} := by ...` \
          for an interactive proof.\n\nDetails:\n{e.toMessageData}"
      else
        throwError "{certCmd}: failed to prove `{fieldName}` automatically.\n\
          Goal:\n  {goalType}\n\n\
          Add `where\n  {fieldName} := by ...` to prove it interactively.\n\n\
          Details:\n{e.toMessageData}"

syntax triggeredOpt := "(" ident " := " term ")"
syntax triggeredProofField := ident " := " term
syntax triggeredWhere := "where" withPosition((colGe triggeredProofField)+)

private structure TriggeredOptions where
  plant : Option Syntax := none
  bounds : Option Syntax := none

private structure TriggeredProofs where
  total : Option Syntax := none
  updateTotal : Option Syntax := none
  closed : Option Syntax := none
  covers : Option Syntax := none
  eqProgram : Option Syntax := none

private def parseOpts (opts : Array Syntax) : TermElabM TriggeredOptions := do
  let mut result : TriggeredOptions := {}
  for opt in opts do
    let key := opt[1].getId
    let val := opt[3]
    match key with
    | `plant => result := { result with plant := some val }
    | `bounds => result := { result with bounds := some val }
    | _ =>
      throwErrorAt opt "unknown option `{key}` (expected `plant` or `bounds`; \
        put proof overrides in `where` on `certify_event` / `certify_timed`)"
  return result

private def parseProofs (whereStx? : Option (TSyntax ``triggeredWhere))
    (isEvent : Bool) : TermElabM TriggeredProofs := do
  let mut result : TriggeredProofs := {}
  let some stx := whereStx? | return result
  match stx with
  | `(triggeredWhere| where $fields:triggeredProofField*) =>
    for field in fields do
      match field with
      | `(triggeredProofField| $key:ident := $val:term) =>
        match key.getId with
        | `total => result := { result with total := some val }
        | `update_total => result := { result with updateTotal := some val }
        | `closed =>
          unless isEvent do
            throwErrorAt key "`closed` is only used by `certify_event`"
          result := { result with closed := some val }
        | `covers =>
          unless isEvent do
            throwErrorAt key "`covers` is only used by `certify_event`"
          result := { result with covers := some val }
        | `eq_program => result := { result with eqProgram := some val }
        | other =>
          throwErrorAt key "unknown proof obligation `{other}` \
            (expected `total`, `update_total`, `closed`, `covers`, or `eq_program`)"
      | _ => throwErrorAt field "expected `<field> := <proof>`"
  | _ => throwErrorAt stx "invalid `where` proof block"
  return result

private structure LoopParts where
  initial : Expr
  accumulatorType : Expr
  step : Expr
  resultMap : Option Expr

/-- Read the loop and its optional pure return map. -/
private def extractLoopParts (body : Expr) : MetaM LoopParts := do
  let body' ← stripLetsAndMatches body
  let some (chooseN, contN) ← matchBind? body'
    | throwError "expected `let n ← choose ℕ` at top of hybrid program body"
  unless ← isDefEq chooseN (mkApp (Lean.mkConst ``CPSLib.choose [.zero]) (Lean.mkConst ``Nat)) do
    throwError "expected `let n ← choose ℕ`, got {chooseN}"
  lambdaBoundedTelescope contN 1 fun nVars afterN => do
    if nVars.size != 1 then
      throwError "expected binder for `n` in `let n ← choose ℕ`"
    let (forInExpr, postOut?) ←
      match ← matchBind? afterN with
      | some (lhs, rhs) =>
        if (← matchForIn? lhs).isSome then
          pure (lhs, some rhs)
        else
          throwError "expected `for _ in [:n] do ...` after `let n ← choose ℕ`"
      | none =>
        if (← matchForIn? afterN).isSome then
          pure (afterN, none)
        else
          throwError "expected `for _ in [:n] do ...` after `let n ← choose ℕ`"
    let some (range, initial, step) ← matchForIn? forInExpr
      | throwError "expected `for _ in [:n] do ...`"
    let n := nVars[0]!
    let expectedRange := mkApp4 (Lean.mkConst ``Std.Legacy.Range.mk) (mkNatLit 0) n (mkNatLit 1)
      (Lean.mkConst ``Nat.zero_lt_one)
    unless ← isDefEq range expectedRange do
      throwError "expected loop range `[:n]` for the chosen iteration count, got {range}"
    for e in #[initial, step] ++ postOut?.toArray do
      if e.containsFVar n.fvarId! then
        throwError "the iteration count may only be used in the loop range `[:n]`"
    let accumulatorType ← inferType initial
    let resultMap ← postOut?.bindM fun post =>
      withLocalDeclD `result accumulatorType fun result => do
        let ret ← stripLetsAndMatches (mkApp post result).headBeta
        unless ret.isAppOfArity ``Pure.pure 4 do
          throwError "expected a pure return expression after the loop, got {ret}"
        let value := ret.appArg!
        if ← isDefEq value result then return none
        return some (← mkLambdaFVars #[result] value)
    return ⟨initial, accumulatorType, step, resultMap⟩

private def realZero : MetaM Expr :=
  mkAppOptM ``OfNat.ofNat #[some (Lean.mkConst ``Real), some (mkNatLit 0), none]

private def checkEvolutionStart (start st : Expr) : MetaM Unit := do
  let expected ← mkAppM ``Prod.mk #[st, ← realZero]
  unless ← isDefEq start expected do
    throwError "expected evolution to start at `(st, 0)` with the current state, got {start}"

private def domainAt (domain stateWithClock : Expr) : MetaM Expr := do
  let body ← stripLetsAndMatches (mkApp domain stateWithClock).headBeta
  let (body, _) ← dsimp body (← Simp.mkContext)
  return body

private inductive AccumulatorShape where
  | state
  | full
  | withParam
  deriving BEq

private structure StepParts where
  stateType : Expr
  controlType : Expr
  modeType : Option Expr
  controller : Expr
  evolution : Expr
  update : Option Expr
  shape : AccumulatorShape

private def evolutionBranches (e : Expr) : MetaM (Array Expr) := do
  if let some (left, right) ← matchOrElse? e then return #[left, right]
  return #[e]

/-- Recover the controller and evolution, optionally after an update of the discrete state. -/
private def extractStepParts (accTy stepFn : Expr) : MetaM StepParts := do
  lambdaBoundedTelescope stepFn 2 fun stepVars stepBody => do
    if stepVars.size != 2 then
      throwError "expected `for _ in [:n] do` loop body"
    let acc := stepVars[1]!
    let index := stepVars[0]!
    let some (first, afterFirst) ← matchBind? stepBody
      | throwError "expected controller step `u ← ...` inside `for` loop"
    let readStep (ctrlRaw afterCtrl : Expr) (update : Option (Expr × Expr)) :
        MetaM StepParts :=
      lambdaBoundedTelescope afterCtrl 1 fun uVars afterU => do
        if uVars.size != 1 then
          throwError "expected control variable binder after controller step"
        let u := uVars[0]!
        let ctrlTy ← inferType u
        let some (evolveRaw, afterEv) ← matchBind? afterU
          | throwError "expected `evolve` step after controller inside `for` loop"
        let clockTy := Lean.mkConst ``Real
        let stTy ← mkFreshExprMVar (mkSort (.succ .zero))
        let evolutionTy ← mkAppM ``Prod #[stTy, clockTy]
        let monad := Lean.mkConst ``SetM [.zero]
        unless ← isDefEq (← inferType evolveRaw) (mkApp monad evolutionTy) do
          throwError "expected `evolve` to return a state and real clock"
        let stTy ← instantiateMVars stTy
        let ctrlClockTy ← mkAppM ``Prod #[ctrlTy, clockTy]
        let fullAccTy ← mkAppM ``Prod #[stTy, ctrlClockTy]
        let modeTy? ← update.mapM fun (_, nextMode) => inferType nextMode
        let shape ← match modeTy? with
          | some modeTy => do
            unless ← isDefEq accTy (← mkAppM ``Prod #[modeTy, fullAccTy]) do
              throwError "expected an update loop to carry `(mode, state, control, clock)`"
            pure AccumulatorShape.withParam
          | none =>
            if ← isDefEq accTy stTy then pure AccumulatorShape.state
            else do
              unless ← isDefEq accTy fullAccTy do
                throwError "expected the loop to carry state or `(state, control, clock)`"
              pure AccumulatorShape.full
        let current := if shape == .withParam then Expr.proj ``Prod 1 acc else acc
        let currentState := if shape == .state then current else Expr.proj ``Prod 0 current
        for branch in ← evolutionBranches evolveRaw do
          if let some (_, _, start) ← matchEvolve? branch then
            checkEvolutionStart start currentState
        withLocalDeclD `result (← instantiateMVars evolutionTy) fun result => do
          let nextState := Expr.proj ``Prod 0 result
          let next ← if shape == .state then pure nextState else do
            let ctrlClock ← mkAppM ``Prod.mk #[u, Expr.proj ``Prod 1 result]
            mkAppM ``Prod.mk #[nextState, ctrlClock]
          let next ← match update with
            | some (_, nextMode) => mkAppM ``Prod.mk #[nextMode, next]
            | none => pure next
          let expected ← mkPure monad (← mkAppM ``ForInStep.yield #[next])
          let actual ← stripLetsAndMatches (mkApp afterEv result).headBeta
          unless ← isDefEq actual expected do
            throwError "expected the loop to continue with the evolution result, got {actual}"
        withLocalDeclD `st stTy fun st => do
          match update, modeTy? with
          | some (action, nextMode), some modeTy =>
            withLocalDeclD `k modeTy fun oldMode => do
              let full ← mkAppM ``Prod.mk #[st, Expr.proj ``Prod 1 current]
              let replacement ← mkAppM ``Prod.mk #[oldMode, full]
              let replaceAcc (e : Expr) : MetaM Expr := do
                let e := e.replaceFVar acc replacement
                let e := (← dsimp e (← Simp.mkContext)).1
                if e.containsFVar index.fvarId! then
                  throwError
                    "the update, controller, and evolution must be independent of the loop index"
                if e.containsFVar acc.fvarId! then
                  throwError
                    "the update, controller, and evolution cannot depend on the previous control \
                     or clock"
                return e
              let ctrlBody ← replaceAcc ctrlRaw
              let evolveBody ← replaceAcc evolveRaw
              if ctrlBody.containsFVar oldMode.fvarId! || evolveBody.containsFVar oldMode.fvarId!
              then
                throwError "the controller and evolution must use the updated discrete state"
              let updateBody ← replaceAcc action
              return {
                stateType := stTy
                controlType := ctrlTy
                modeType := some modeTy
                controller := ← mkLambdaFVars #[nextMode, st] ctrlBody
                evolution := ← mkLambdaFVars #[nextMode, st, u] evolveBody
                update := some (← mkLambdaFVars #[oldMode, st] updateBody)
                shape }
          | _, _ =>
            let replacement ← if shape == .state then pure st else
              mkAppM ``Prod.mk #[st, Expr.proj ``Prod 1 current]
            let replaceAcc (e : Expr) : MetaM Expr := do
              let e := e.replaceFVar acc replacement
              let e ← if shape == .state then pure e.headBeta
                else pure (← dsimp e (← Simp.mkContext)).1
              if e.containsFVar index.fvarId! then
                throwError "the controller and evolution must be independent of the loop index"
              if e.containsFVar acc.fvarId! then
                throwError
                  "the controller and evolution cannot depend on the previous control or clock"
              return e
            let ctrlBody ← replaceAcc ctrlRaw
            let evolveBody ← replaceAcc evolveRaw
            return {
              stateType := stTy
              controlType := ctrlTy
              modeType := none
              controller := ← mkLambdaFVars #[st] ctrlBody
              evolution := ← mkLambdaFVars #[st, u] evolveBody
              update := none
              shape }
    let hasUpdate ← lambdaBoundedTelescope afterFirst 1 fun vars after => do
      unless vars.size == 1 do throwError "expected a binder after the first loop action"
      let some (second, _) ← matchBind? after
        | throwError "expected a controller followed by an evolution inside the loop"
      let branches ← evolutionBranches second
      return !(← branches.anyM fun branch => return (← matchEvolve? branch).isSome)
    if hasUpdate then
      lambdaBoundedTelescope afterFirst 1 fun vars after => do
        let some (ctrlRaw, afterCtrl) ← matchBind? after
          | throwError "expected a controller after the discrete update"
        readStep ctrlRaw afterCtrl (some (first, vars[0]!))
    else
      readStep first afterFirst none

private def proveProgramEquivalence (sourceName modelName : Name) (goal : Expr)
    (projectionProof : Option Expr) (userProof? : Option Syntax)
    (isEvent isAttr : Bool) : TermElabM Expr := do
  if let some stx := userProof? then
    let proof ← elabTermEnsuringType stx goal
    synthesizeSyntheticMVarsNoPostponing
    return ← instantiateMVars proof
  let source := mkCIdent sourceName
  let model := mkCIdent modelName
  if let some bridge := projectionProof then
    let name := (← getLCtx).getUnusedName `loopProjection
    withLocalDeclD name (← inferType bridge) fun h => do
      let proof ← proveObligation goal none (← `(tactic|
        simpa only [$source:ident, $model:ident, EventModel.program, TimedModel.program,
          inLoop, eventFlow, timedFlow, Prod.mk.eta, map_eq_pure_bind, bind_assoc, bind_pure,
          pure_bind, and_assoc, true_and, and_true] using $(mkIdent name)))
        "eq_program" sourceName isEvent isAttr
      return mkApp (← mkLambdaFVars #[h] proof) bridge
  else
    proveObligation goal none (← `(tactic|
      simp only [$source:ident, $model:ident, EventModel.program, TimedModel.program,
        ParamEventModel.program, ParamTimedModel.program, Prod.mk.eta, map_eq_pure_bind,
        bind_assoc, bind_pure, pure_bind, and_assoc, true_and, and_true]))
      "eq_program" sourceName isEvent isAttr

private def mapProgram (f program : Expr) : MetaM Expr :=
  mkAppOptM ``Functor.map #[some (Lean.mkConst ``SetM [.zero]), none, none, none, some f,
    some program]

private def addProgramEquivalence (sourceName modelName : Name) (levels : List Name)
    (params : Array Expr) (model : Expr) (loop : LoopParts) (shape : AccumulatorShape)
    (userEqProof? : Option Syntax) (isAttr : Bool) : TermElabM Unit := do
  let modelType ← whnf (← inferType model)
  let isEvent := modelType.isAppOf ``EventModel || modelType.isAppOf ``ParamEventModel
  let plant := modelType.appArg!
  let ctrlTy := if shape == .withParam then modelType.getArg! 2 else modelType.getArg! 1
  let addTheorem (extraParams : Array Expr) : TermElabM Unit := do
    let initial := if shape == .withParam then Expr.proj ``Prod 1 loop.initial else loop.initial
    let (st, u, t) ← if shape == .state then
      pure (initial, ← mkAppOptM ``Inhabited.default #[some ctrlTy, none], ← realZero)
    else
      let rest := Expr.proj ``Prod 1 initial
      pure (Expr.proj ``Prod 0 initial, Expr.proj ``Prod 0 rest, Expr.proj ``Prod 1 rest)
    let program ← if shape == .withParam then
      let name := if isEvent then ``ParamEventModel.program else ``ParamTimedModel.program
      mkAppM name #[model, Expr.proj ``Prod 0 loop.initial, st, u, t]
    else
      let name := if isEvent then ``EventModel.program else ``TimedModel.program
      mkAppM name #[model, st, u, t]
    let (run, projectionProof) ← if shape != .state then pure (program, none) else do
      let controller ← mkProjection model `controller
      let dynamics ← mkProjection plant `dynamics
      let domain ← mkProjection plant `domain
      let (controller, flow) ← if isEvent then
        let regions ← mkProjection model `regions
        let flow ← mkAppM ``eventFlow #[dynamics, domain, ← mkProjection regions `eventRegion,
          ← mkProjection regions `outsideRegion]
        pure (controller, flow)
      else
        let delay ← mkProjection model `maxDelay
        let flow ← mkAppM ``timedFlow #[dynamics, domain, ← mkProjection delay `val]
        pure (mkApp controller delay, flow)
      let ctrlClockTy ← mkAppM ``Prod #[ctrlTy, Lean.mkConst ``Real]
      let project ← mkAppOptM ``Prod.fst #[some loop.accumulatorType, some ctrlClockTy]
      let run ← mapProgram project program
      let bridge ← mkAppM ``fst_map_inLoop #[controller, flow, st, u, t]
      pure (run, some (← mkEqSymm bridge))
    let (rhs, projectionProof) ← match loop.resultMap with
      | none => pure (run, projectionProof)
      | some resultMap =>
        let rhs ← mapProgram resultMap run
        let projectionProof ← projectionProof.mapM fun bridge => do
          withLocalDeclD `run (← inferType run) fun res => do
            let mapped ← mapProgram resultMap res
            mkCongrArg (← mkLambdaFVars #[res] mapped) bridge
        pure (rhs, projectionProof)
    let lhs := mkAppN (Lean.mkConst sourceName (levels.map Level.param)) params
    let goal ← mkEq lhs rhs
    let proof ← proveProgramEquivalence sourceName modelName goal projectionProof
      userEqProof? isEvent isAttr
    if userEqProof?.isNone && proof.hasSorry then
      throwError "the generated program equivalence contains a sorry"
    let args := params ++ extraParams
    addDecl (.thmDecl {
      name := sourceName ++ `eq_program
      levelParams := levels
      type := ← mkForallFVars args goal
      value := ← mkLambdaFVars args proof })
  let inhabited ← mkAppM ``Inhabited #[ctrlTy]
  if (← synthInstance? inhabited).isSome then
    addTheorem #[]
  else
    withLocalDecl ((← getLCtx).getUnusedName `instControl) .instImplicit inhabited fun inst =>
      addTheorem #[inst]

private def addTriggeredModel (sourceName : Name) (levels : List Name) (params : Array Expr)
    (modelType modelValue : Expr) (loop : LoopParts) (shape : AccumulatorShape)
    (userEqProof? : Option Syntax) (isAttr : Bool) : TermElabM Unit := do
  let modelParams ← collectNeededParams params #[modelType, modelValue]
  let modelName := sourceName ++ `model
  let savedEnv ← getEnv
  try
    withOptions (fun opts => Elab.async.set opts false) do
      addAndCompile (.defnDecl {
        name := modelName
        levelParams := levels
        type := ← mkForallFVars modelParams modelType
        value := ← mkLambdaFVars modelParams modelValue
        hints := .regular 0
        safety := .safe })
      enableRealizationsForConst modelName
      let model := mkAppN (Lean.mkConst modelName (levels.map Level.param)) modelParams
      addProgramEquivalence sourceName modelName levels params model loop shape
        userEqProof? isAttr
  catch e =>
    setEnv savedEnv
    throw e
  let isEvent := modelType.isAppOf ``EventModel || modelType.isAppOf ``ParamEventModel
  let tag := if isAttr then
    (if isEvent then "@[event_triggered]" else "@[time_triggered]")
  else
    (if isEvent then "certify_event" else "certify_timed")
  logInfo m!"{tag}: generated `{modelName}` and `{sourceName ++ `eq_program}`"

private def proveTotal (proofs : TriggeredProofs) (plant bounds controller : Expr)
    (step : StepParts) (declName : Name) (isEvent isAttr : Bool) : TermElabM Expr := do
  let plantDomain ← mkProjection plant `domain
  let goal ← match step.modeType with
    | some modeTy =>
      withLocalDeclD `hb bounds fun hb =>
      withLocalDeclD `k modeTy fun k =>
      withLocalDeclD `st step.stateType fun st => do
        withLocalDeclD `hd (mkApp2 plantDomain k st) fun hd => do
          let run ← mkAppM ``SetM.run #[(mkApp2 controller k st).headBeta]
          let nonempty ← mkAppM ``Set.Nonempty #[run]
          mkForallFVars #[hb, k, st, hd] nonempty
    | none =>
      withLocalDeclD `hb bounds fun hb =>
      withLocalDeclD `st step.stateType fun st => do
        withLocalDeclD `hd (mkApp plantDomain st) fun hd => do
          let run ← mkAppM ``SetM.run #[(mkApp controller st).headBeta]
          let nonempty ← mkAppM ``Set.Nonempty #[run]
          mkForallFVars #[hb, st, hd] nonempty
  proveObligation goal proofs.total (← `(tactic| controller_total))
    "total" declName isEvent isAttr

private def proveUpdateTotal (proofs : TriggeredProofs) (plant bounds updateFn modeTy : Expr)
    (step : StepParts) (declName : Name) (isEvent isAttr : Bool) : TermElabM Expr := do
  let plantDomain ← mkProjection plant `domain
  let goal ←
    withLocalDeclD `hb bounds fun hb =>
    withLocalDeclD `k modeTy fun k =>
    withLocalDeclD `st step.stateType fun st =>
    withLocalDeclD `hd (mkApp2 plantDomain k st) fun hd => do
      let updRun ← mkAppM ``SetM.run #[(mkApp2 updateFn k st).headBeta]
      let body ← withLocalDeclD `k' modeTy fun k' => do
        let hMem ← mkAppM ``Membership.mem #[updRun, k']
        let hDom' := (mkApp2 plantDomain k' st).headBeta
        let conj ← mkAppM ``And #[hMem, hDom']
        mkAppM ``Exists #[← mkLambdaFVars #[k'] conj]
      mkForallFVars #[hb, k, st, hd] body
  proveObligation goal proofs.updateTotal (← `(tactic| update_total))
    "update_total" declName isEvent isAttr

private def buildEventRegions (stTy topInst evRegion outRegion : Expr)
    (proofs : TriggeredProofs) (declName : Name) (isAttr : Bool) : TermElabM Expr := do
  let evSet := mkApp2 (Lean.mkConst ``setOf [Level.zero]) stTy evRegion
  let closedGoal := mkApp3 (Lean.mkConst ``IsClosed [Level.zero]) stTy topInst evSet
  let closedProof ← proveObligation closedGoal proofs.closed (← `(tactic| event_closed))
    "closed" declName true isAttr
  let coversGoal ← withLocalDeclD `st stTy fun st => do
    let cc := mkApp4 (Lean.mkConst ``CPSLib.closedComplement) stTy topInst evRegion st
    mkForallFVars #[st] (← mkArrow cc (mkApp outRegion st).headBeta)
  let coversProof ← proveObligation coversGoal proofs.covers
    (← `(tactic| (unfold CPSLib.closedComplement; event_outside_covers)))
    "covers" declName true isAttr
  return mkApp6 (Lean.mkConst ``CPSLib.EventRegions.mk)
    stTy topInst evRegion closedProof outRegion coversProof

private def buildParamEventRegions (modeTy stTy topInst evRegFn outRegFn : Expr)
    (proofs : TriggeredProofs) (declName : Name) (isAttr : Bool) : TermElabM Expr := do
  let closedGoal ← withLocalDeclD `k modeTy fun k => do
    let evSet := mkApp2 (Lean.mkConst ``setOf [Level.zero]) stTy (mkApp evRegFn k).headBeta
    mkForallFVars #[k] (mkApp3 (Lean.mkConst ``IsClosed [Level.zero]) stTy topInst evSet)
  let closedProof ← proveObligation closedGoal proofs.closed
    (← `(tactic| (intro _; event_closed)))
    "closed" declName true isAttr
  let coversGoal ← withLocalDeclD `k modeTy fun k =>
    withLocalDeclD `st stTy fun st => do
      let evRegion := (mkApp evRegFn k).headBeta
      let outRegion := (mkApp outRegFn k).headBeta
      let cc := mkApp4 (Lean.mkConst ``CPSLib.closedComplement) stTy topInst evRegion st
      mkForallFVars #[k, st] (← mkArrow cc (mkApp outRegion st).headBeta)
  let coversProof ← proveObligation coversGoal proofs.covers
    (← `(tactic| (intro _; unfold CPSLib.closedComplement; event_outside_covers)))
    "covers" declName true isAttr
  withLocalDeclD `k modeTy fun k => do
    let evRegion := (mkApp evRegFn k).headBeta
    let outRegion := (mkApp outRegFn k).headBeta
    let rk := mkApp6 (Lean.mkConst ``CPSLib.EventRegions.mk)
      stTy topInst evRegion (mkApp closedProof k) outRegion (mkApp coversProof k)
    mkLambdaFVars #[k] rk

/-- Extract `(dynFn, domFn, evRegFn, outRegFn, odeTy)` for a fixed-mode evolution body. -/
private def extractEventBranch (stTy ctrlTy : Expr) (evForStU : Expr → Expr → Expr)
    (suppliedDyn? suppliedDom? : Option Expr) :
    MetaM (Expr × Expr × Expr × Expr × Expr) := do
  withLocalDeclD `st stTy fun stVar =>
  withLocalDeclD `u ctrlTy fun uVar => do
    let evExpr := (evForStU stVar uVar).headBeta
    let some (ev1, ev2) ← matchOrElse? evExpr
      | throwError "expected `evolve ... <|> evolve ...` in loop body"
    let some (ode1, dom1, _) ← matchEvolve? ev1
      | throwError "left branch of `<|>` must be `evolve ...`"
    let some (ode2, dom2, _) ← matchEvolve? ev2
      | throwError "right branch of `<|>` must be `evolve ...`"
    let dyn1 ← extractOdeDyn ode1
    let dyn2 ← extractOdeDyn ode2
    if !(← isDefEq dyn1 dyn2) then
      throwError "ODEs in the two `<|>` branches must match:\nleft:  {dyn1}\nright: {dyn2}"
    let odeTy ← inferType dyn1
    let dynFn ← mkLambdaFVars #[uVar] dyn1
    withLocalDeclD `t (Lean.mkConst ``Real) fun tVar => do
      let stT := mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) stTy (Lean.mkConst ``Real)
        stVar tVar
      let d1 ← domainAt dom1 stT
      let d2 ← domainAt dom2 stT
      if d1.containsFVar tVar.fvarId! || d2.containsFVar tVar.fvarId! then
        throwError "event-triggered domains must not depend on clock `t`"
      let (evBody, outBody, domBody) ←
        match suppliedDyn?, suppliedDom? with
        | some pDyn, some pDom =>
          let pDomSt := (mkApp pDom stVar).headBeta
          if !(← isDefEq pDyn dynFn) then
            throwError "supplied `plant.dynamics` does not match ODE"
          let stripDom (d : Expr) : MetaM Expr := do
            if d.isAppOfArity ``And 2 then
              if ← isDefEq (d.getArg! 1) pDomSt then
                return d.getArg! 0
            return d
          pure (← stripDom d1, ← stripDom d2, pDomSt)
        | _, _ =>
          let (p1, p2, common) ← splitCommonSuffix (flattenAnd d1) (flattenAnd d2)
          pure (rebuildAnd p1, rebuildAnd p2, rebuildAnd common)
      return (dynFn, ← mkLambdaFVars #[stVar] domBody,
        ← mkLambdaFVars #[stVar] evBody, ← mkLambdaFVars #[stVar] outBody, odeTy)

/-- Extract `(dynFn, domFn, maxDelayExpr, odeTy)` for a fixed-mode timed evolution body. -/
private def extractTimedBranch (stTy ctrlTy : Expr) (evForStU : Expr → Expr → Expr)
    (forbiddenDelayVars : Array Expr) (suppliedDyn? suppliedDom? : Option Expr) :
    MetaM (Expr × Expr × Expr × Expr) := do
  withLocalDeclD `st stTy fun stVar =>
  withLocalDeclD `u ctrlTy fun uVar => do
    let evExpr := (evForStU stVar uVar).headBeta
    let some (ode1, dom1, _) ← matchEvolve? evExpr
      | throwError "expected single `evolve ...` in loop body"
    let dyn1 ← extractOdeDyn ode1
    let odeTy ← inferType dyn1
    let dynFn ← mkLambdaFVars #[uVar] dyn1
    withLocalDeclD `t (Lean.mkConst ``Real) fun tVar => do
      let stT := mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) stTy (Lean.mkConst ``Real)
        stVar tVar
      let d1 ← domainAt dom1 stT
      let (clockBound, domBody) ←
        if d1.isAppOfArity ``And 2 then
          pure (d1.getArg! 0, d1.getArg! 1)
        else
          pure (d1, Lean.mkConst ``True)
      if domBody.containsFVar tVar.fvarId! then
        throwError "the plant domain must be independent of the clock"
      if !(clockBound.isAppOfArity ``LE.le 4) then
        throwError "expected clock bound `t ≤ maxDelay`, got {clockBound}"
      let lhs := clockBound.getArg! 2
      let rhs := clockBound.getArg! 3
      if !(← isDefEq lhs tVar) then
        throwError "expected `t ≤ maxDelay`, got {clockBound}"
      let maxDelayExpr ←
        if rhs.isAppOfArity ``Subtype.val 3 then
          let inner := rhs.getArg! 2
          let innerTy ← inferType inner
          if ← isDefEq innerTy (Lean.mkConst ``CPSLib.PosReal) then
            pure inner
          else
            throwError "delay bound must have type `PosReal`, got {innerTy}"
        else
          throwError "delay bound must be a `PosReal` (got {rhs})"
      if (forbiddenDelayVars ++ #[stVar, uVar, tVar]).any
          (fun x => maxDelayExpr.containsFVar x.fvarId!) then
        throwError "the maximum delay must be fixed across loop iterations"
      let domFn ← mkLambdaFVars #[stVar] domBody
      if let (some pDyn, some pDom) := (suppliedDyn?, suppliedDom?) then
        unless ← isDefEq pDyn dynFn do
          throwError "supplied `plant.dynamics` does not match the ODE"
        unless ← isDefEq pDom domFn do
          throwError "supplied `plant.domain` does not match the evolution domain \
            after removing the clock bound"
      return (dynFn, domFn, maxDelayExpr, odeTy)

/-- Core implementation shared by `@[event_triggered]` and `certify_event`. -/
private def certifyEvent (declName : Name) (opts : TriggeredOptions) (proofs : TriggeredProofs)
    (isAttr : Bool) : TermElabM Unit := do
  let info ← getConstInfoDefn declName
  lambdaTelescope info.value fun xs body => do
    let loop ← extractLoopParts body
    let step ← extractStepParts loop.accumulatorType loop.step
    let stTy := step.stateType
    let ctrlTy := step.controlType
    let suppliedPlant ← opts.plant.mapM fun stx => elabOptTerm stx
    let boundsExpr ←
      match opts.bounds with
      | some bStx => elabOptTerm bStx (some (mkSort Level.zero))
      | none => pure (Lean.mkConst ``True)
    let topInst ← synthInstance (mkApp (Lean.mkConst ``TopologicalSpace [Level.zero]) stTy)
    match step.modeType, step.update with
    | some modeTy, some updateFn =>
      let (dynFn, domFn, evRegFn, outRegFn, odeTy) ←
        withLocalDeclD `k modeTy fun mode => do
          let supDyn? ← suppliedPlant.mapM fun p => return mkApp (← mkProjection p `dynamics) mode
          let supDom? ← suppliedPlant.mapM fun p => return mkApp (← mkProjection p `domain) mode
          let (d, dm, ev, out, odeTy) ← extractEventBranch stTy ctrlTy
            (fun st u => mkApp3 step.evolution mode st u) supDyn? supDom?
          return (← mkLambdaFVars #[mode] d, ← mkLambdaFVars #[mode] dm,
            ← mkLambdaFVars #[mode] ev, ← mkLambdaFVars #[mode] out, odeTy)
      let plantExpr := suppliedPlant.getD (mkApp6 (Lean.mkConst ``CPSLib.ParamPlant.mk)
        modeTy stTy ctrlTy odeTy dynFn domFn)
      let regions ← buildParamEventRegions modeTy stTy topInst evRegFn outRegFn
        proofs declName isAttr
      let updateTotal ← proveUpdateTotal proofs plantExpr boundsExpr updateFn modeTy step
        declName true isAttr
      let total ← proveTotal proofs plantExpr boundsExpr step.controller step declName true isAttr
      let modelVal := mkAppN (Lean.mkConst ``CPSLib.ParamEventModel.mk)
        #[modeTy, stTy, ctrlTy, odeTy, topInst, plantExpr, regions, updateFn, step.controller,
          boundsExpr, updateTotal, total]
      let modelTy := mkApp6 (Lean.mkConst ``CPSLib.ParamEventModel)
        modeTy stTy ctrlTy odeTy topInst plantExpr
      addTriggeredModel declName info.levelParams xs modelTy modelVal loop step.shape
        proofs.eqProgram isAttr
    | _, _ =>
      if let some stx := proofs.updateTotal then
        throwErrorAt stx "`update_total` is only used for loops with a discrete update"
      let supDyn? ← suppliedPlant.mapM fun p => mkProjection p `dynamics
      let supDom? ← suppliedPlant.mapM fun p => mkProjection p `domain
      let (dynFn, domFn, evRegFn, outRegFn, odeTy) ← extractEventBranch stTy ctrlTy
        (fun st u => mkApp2 step.evolution st u) supDyn? supDom?
      let plantExpr := suppliedPlant.getD (mkApp5 (Lean.mkConst ``CPSLib.Plant.mk)
        stTy ctrlTy odeTy dynFn domFn)
      let regions ← buildEventRegions stTy topInst evRegFn outRegFn proofs declName isAttr
      let total ← proveTotal proofs plantExpr boundsExpr step.controller step declName true isAttr
      let modelVal := mkApp9 (Lean.mkConst ``CPSLib.EventModel.mk)
        stTy ctrlTy odeTy topInst plantExpr regions step.controller boundsExpr total
      let modelTy := mkApp5 (Lean.mkConst ``CPSLib.EventModel) stTy ctrlTy odeTy topInst plantExpr
      addTriggeredModel declName info.levelParams xs modelTy modelVal loop step.shape
        proofs.eqProgram isAttr

/-- Core implementation shared by `@[time_triggered]` and `certify_timed`. -/
private def certifyTimed (declName : Name) (opts : TriggeredOptions) (proofs : TriggeredProofs)
    (isAttr : Bool) : TermElabM Unit := do
  let info ← getConstInfoDefn declName
  lambdaTelescope info.value fun xs body => do
    let loop ← extractLoopParts body
    let step ← extractStepParts loop.accumulatorType loop.step
    let stTy := step.stateType
    let ctrlTy := step.controlType
    let suppliedPlant ← opts.plant.mapM fun stx => elabOptTerm stx
    let boundsExpr ←
      match opts.bounds with
      | some bStx => elabOptTerm bStx (some (mkSort Level.zero))
      | none => pure (Lean.mkConst ``True)
    match step.modeType, step.update with
    | some modeTy, some updateFn =>
      let (dynFn, domFn, maxDelayExpr, odeTy) ←
        withLocalDeclD `k modeTy fun mode => do
          let supDyn? ← suppliedPlant.mapM fun p => return mkApp (← mkProjection p `dynamics) mode
          let supDom? ← suppliedPlant.mapM fun p => return mkApp (← mkProjection p `domain) mode
          let (d, dm, maxDelay, odeTy) ← extractTimedBranch stTy ctrlTy
            (fun st u => mkApp3 step.evolution mode st u) #[mode] supDyn? supDom?
          return (← mkLambdaFVars #[mode] d, ← mkLambdaFVars #[mode] dm, maxDelay, odeTy)
      let plantExpr := suppliedPlant.getD (mkApp6 (Lean.mkConst ``CPSLib.ParamPlant.mk)
        modeTy stTy ctrlTy odeTy dynFn domFn)
      let timedCtrl ← withLocalDeclD `delay (Lean.mkConst ``CPSLib.PosReal) fun delay => do
        let ctrl := if maxDelayExpr.isFVar then step.controller.replaceFVar maxDelayExpr delay
          else step.controller
        mkLambdaFVars #[delay] ctrl
      let updateTotal ← proveUpdateTotal proofs plantExpr boundsExpr updateFn modeTy step
        declName false isAttr
      let total ← proveTotal proofs plantExpr boundsExpr (mkApp timedCtrl maxDelayExpr) step
        declName false isAttr
      let modelVal := mkAppN (Lean.mkConst ``CPSLib.ParamTimedModel.mk)
        #[modeTy, stTy, ctrlTy, odeTy, plantExpr, maxDelayExpr, updateFn, timedCtrl, boundsExpr,
          updateTotal, total]
      let modelTy := mkApp5 (Lean.mkConst ``CPSLib.ParamTimedModel)
        modeTy stTy ctrlTy odeTy plantExpr
      addTriggeredModel declName info.levelParams xs modelTy modelVal loop step.shape
        proofs.eqProgram isAttr
    | _, _ =>
      if let some stx := proofs.updateTotal then
        throwErrorAt stx "`update_total` is only used for loops with a discrete update"
      let supDyn? ← suppliedPlant.mapM fun p => mkProjection p `dynamics
      let supDom? ← suppliedPlant.mapM fun p => mkProjection p `domain
      let (dynFn, domFn, maxDelayExpr, odeTy) ← extractTimedBranch stTy ctrlTy
        (fun st u => mkApp2 step.evolution st u) #[] supDyn? supDom?
      let plantExpr := suppliedPlant.getD (mkApp5 (Lean.mkConst ``CPSLib.Plant.mk)
        stTy ctrlTy odeTy dynFn domFn)
      let timedCtrl ← withLocalDeclD `delay (Lean.mkConst ``CPSLib.PosReal) fun delay => do
        let ctrl := if maxDelayExpr.isFVar then step.controller.replaceFVar maxDelayExpr delay
          else step.controller
        mkLambdaFVars #[delay] ctrl
      let total ← proveTotal proofs plantExpr boundsExpr (mkApp timedCtrl maxDelayExpr) step
        declName false isAttr
      let modelVal := mkApp8 (Lean.mkConst ``CPSLib.TimedModel.mk)
        stTy ctrlTy odeTy plantExpr maxDelayExpr timedCtrl boundsExpr total
      let modelTy := mkApp4 (Lean.mkConst ``CPSLib.TimedModel) stTy ctrlTy odeTy plantExpr
      addTriggeredModel declName info.levelParams xs modelTy modelVal loop step.shape
        proofs.eqProgram isAttr

syntax (name := eventTriggeredAttr) "event_triggered" (ppSpace triggeredOpt)* : attr
syntax (name := timeTriggeredAttr) "time_triggered" (ppSpace triggeredOpt)* : attr

initialize registerBuiltinAttribute {
  name := `eventTriggeredAttr
  descr := "Generate an EventModel / ParamEventModel and program equivalence theorem."
  applicationTime := .afterCompilation
  add := fun declName stx _ => do
    let opts := stx[1].getArgs
    discard <| MetaM.run' <| TermElabM.run' do
      certifyEvent declName (← parseOpts opts) {} (isAttr := true)
}

initialize registerBuiltinAttribute {
  name := `timeTriggeredAttr
  descr := "Generate a TimedModel / ParamTimedModel and program equivalence theorem."
  applicationTime := .afterCompilation
  add := fun declName stx _ => do
    let opts := stx[1].getArgs
    discard <| MetaM.run' <| TermElabM.run' do
      certifyTimed declName (← parseOpts opts) {} (isAttr := true)
}

/-- Certify an event-triggered hybrid program `target`, generating `target.model` and
`target.eq_program` with interactive Infoview support for optional `where` proof overrides
(`total`, `update_total`, `closed`, `covers`, `eq_program`). -/
elab "certify_event " target:ident opts:triggeredOpt* proofs:(triggeredWhere)? : command =>
  Command.runTermElabM fun _ => do
    let declName ← realizeGlobalConstNoOverloadWithInfo target
    let opts ← parseOpts (opts.map (·.raw))
    let proofs ← parseProofs proofs (isEvent := true)
    certifyEvent declName opts proofs (isAttr := false)

/-- Certify a time-triggered hybrid program `target`, generating `target.model` and
`target.eq_program` with interactive Infoview support for optional `where` proof overrides
(`total`, `update_total`, `eq_program`). -/
elab "certify_timed " target:ident opts:triggeredOpt* proofs:(triggeredWhere)? : command =>
  Command.runTermElabM fun _ => do
    let declName ← realizeGlobalConstNoOverloadWithInfo target
    let opts ← parseOpts (opts.map (·.raw))
    let proofs ← parseProofs proofs (isEvent := false)
    certifyTimed declName opts proofs (isAttr := false)

end CPSLib.TriggeredModelAttr

namespace CPSLib

open Lean Meta Elab Term

private def displayOptions (opts : Options) : Options :=
  pp.funBinderTypes.set (pp.explicit.set (pp.notation.set opts true) false) true

/-- Erase quotation scopes from syntax that is only used for display. -/
private def displayTerm (term : Term) : Term :=
  ⟨term.raw.rewriteBottomUp fun
    | stx@(.ident _ _ name _) => mkIdentFrom stx name.eraseMacroScopes
    | stx => stx⟩

private def modelField (value : Expr) (field : Name) : MetaM Expr := do
  let projection ← mkProjection value field
  let some info ← getProjectionFnInfo? projection.getAppFn.constName!
    | return projection
  return (← project? value info.i).getD projection

/-- Print the program of an `EventModel`, `TimedModel`, `ParamEventModel`, or `ParamTimedModel`
as imperative Lean code. The argument can also be a function returning a model. -/
elab "#show_hp " input:term : command => Command.runTermElabM fun _ => do
  let model ← elabTermAndSynthesize input none
  let model ← instantiateMVars model
  forallTelescopeReducing (← inferType model) fun params modelType => do
    let isEvent := modelType.isAppOfArity ``EventModel 5
    let isTimed := modelType.isAppOfArity ``TimedModel 4
    let isParamEvent := modelType.isAppOfArity ``ParamEventModel 6
    let isParamTimed := modelType.isAppOfArity ``ParamTimedModel 5
    unless isEvent || isTimed || isParamEvent || isParamTimed do
      throwErrorAt input
        "expected an EventModel, TimedModel, ParamEventModel, or ParamTimedModel, got {modelType}"
    let plant := modelType.appArg!
    let model := (mkAppN model params).headBeta
    let choose := mkIdent (← unresolveNameGlobalAvoidingLocals ``CPSLib.choose)
    let evolve := mkIdent (← unresolveNameGlobalAvoidingLocals ``CPSLib.evolve)
    let timeODE := mkIdent (← unresolveNameGlobalAvoidingLocals ``Refinement.timeODE)
    if isEvent || isTimed then
      let stateType := modelType.getArg! 0
      let controlType := modelType.getArg! 1
      let display ← withLocalDeclsDND #[(`st, stateType), (`u, controlType),
          (`t, Lean.mkConst ``Real)] fun args => do
        let values ← #[model, plant, args[0]!, args[1]!].foldrM
          (fun x rest => mkAppM ``Prod.mk #[x, rest]) args[2]!
        mkLambdaFVars (params ++ args) values
      let code ← PrettyPrinter.ppUsing display fun expr => do
        let term ← withOptions displayOptions (PrettyPrinter.delab expr)
        let `(fun $binders* => ($model, $plant, $state, $control, $clock)) := term
          | throwError "could not render the model and its program arguments"
        let controller ← if isEvent then
          `(model.controller $state)
        else
          `(model.controller model.maxDelay $state)
        let flow ← if isEvent then
          `($evolve ode (fun (st, (_ : ℝ)) => model.regions.eventRegion st ∧ plant.domain st)
              ($state, 0)
            <|> $evolve ode (fun (st, (_ : ℝ)) => model.regions.outsideRegion st ∧ plant.domain st)
              ($state, 0))
        else
          `($evolve ode (fun (st, t) => t ≤ (model.maxDelay : ℝ) ∧ plant.domain st)
            ($state, (0 : ℝ)))
        let program ← `(fun $binders* => do
          let (model, plant) := ($model, $plant)
          let mut ($state, $control, $clock) := ($state, $control, $clock)
          let n ← $choose:term ℕ
          for _ in [:n] do
            $control:term ← $controller:term
            let ode := (plant.dynamics $control, $timeODE)
            ($state, $clock) ← $flow:term
          return ($state, $control, $clock))
        return displayTerm program
      logInfoAt input (MessageData.ofFormat code)
    else
      let paramType := modelType.getArg! 0
      let stateType := modelType.getArg! 1
      let controlType := modelType.getArg! 2
      let display ← withLocalDeclsDND
          #[(`k, paramType), (`st, stateType), (`u, controlType), (`t, Lean.mkConst ``Real)]
          fun args => do
        let values ← #[model, plant, args[0]!, args[1]!, args[2]!].foldrM
          (fun x rest => mkAppM ``Prod.mk #[x, rest]) args[3]!
        mkLambdaFVars (params ++ args) values
      let code ← PrettyPrinter.ppUsing display fun expr => do
        let term ← withOptions displayOptions (PrettyPrinter.delab expr)
        let `(fun $binders* => ($model, $plant, $param, $state, $control, $clock)) := term
          | throwError "could not render the model and its program arguments"
        let controller ← if isParamEvent then
          `(model.controller $param $state)
        else
          `(model.controller model.maxDelay $param $state)
        let flow ← if isParamEvent then
          `($evolve ode
              (fun (st, (_ : ℝ)) => (model.regions $param).eventRegion st ∧ plant.domain $param st)
              ($state, 0)
            <|> $evolve ode
              (fun (st, (_ : ℝ)) =>
                (model.regions $param).outsideRegion st ∧ plant.domain $param st)
              ($state, 0))
        else
          `($evolve ode (fun (st, t) => t ≤ (model.maxDelay : ℝ) ∧ plant.domain $param st)
            ($state, (0 : ℝ)))
        let program ← `(fun $binders* => do
          let (model, plant) := ($model, $plant)
          let mut ($param, $state, $control, $clock) := ($param, $state, $control, $clock)
          let n ← $choose:term ℕ
          for _ in [:n] do
            $param:term ← model.update $param $state
            $control:term ← $controller:term
            let ode := (plant.dynamics $param $control, $timeODE)
            ($state, $clock) ← $flow:term
          return ($param, $state, $control, $clock))
        return displayTerm program
      logInfoAt input (MessageData.ofFormat code)

/-- Simplify the tuple and lambda wrappers introduced by extraction for display. -/
private def modelDisplayExpr (expr : Expr) : MetaM Expr := do
  let expr ← etaStructReduce (← Core.betaReduce expr) (· == ``Prod)
  Core.transform expr (post := fun e => pure (.done e.eta))

/-- Use Lean's newline separators in each record, including nested records. -/
private def modelDisplayTerm (term : Term) : Term :=
  ⟨(displayTerm term).raw.rewriteBottomUp fun stx =>
    if stx.isOfKind ``Parser.Term.structInstFields then
      stx.modifyArg 0 fun fields =>
        mkNullNode (fields.getArgs.mapIdx fun i field => if i % 2 == 0 then field else mkNullNode)
    else stx⟩

open Lean.Parser.Term in
/-- Print the model generated for a program by `@[event_triggered]`, `@[time_triggered]`,
`certify_event`, or `certify_timed`. -/
elab "#show_model " input:ident : command => Command.runTermElabM fun _ => do
  let modelName := (← realizeGlobalConstNoOverloadWithInfo input) ++ `model
  unless (← getEnv).contains modelName do
    throwErrorAt input "no generated model; use `@[event_triggered]`, `@[time_triggered]`, \
      `certify_event`, or `certify_timed`"
  let info ← getConstInfoDefn modelName
  lambdaTelescope info.value fun params model => do
    let modelType ← whnf (← inferType model)
    let isEvent := modelType.isAppOfArity ``EventModel 5
    let isTimed := modelType.isAppOfArity ``TimedModel 4
    let isParamEvent := modelType.isAppOfArity ``ParamEventModel 6
    let isParamTimed := modelType.isAppOfArity ``ParamTimedModel 5
    unless isEvent || isTimed || isParamEvent || isParamTimed do
      throwErrorAt input
        "expected an EventModel, TimedModel, ParamEventModel, or ParamTimedModel, got {modelType}"
    let env ← getEnv
    let structName := modelType.getAppFn.constName!
    let defaultProofFields ← (getStructureFields env structName).filterMapM fun field => do
      let some tacticDecl := getAutoParamFnForField? env structName field | return none
      unless ← isProp (← inferType (← mkProjection model field)) do return none
      let tactic ← ofExcept <| evalSyntaxConstant env (← getOptions) tacticDecl
      let tactic : TSyntax ``Parser.Tactic.tacticSeq := ⟨tactic⟩
      some <$> `(structInstField| $(mkIdent field):ident := by $tactic)
    let plant := modelType.appArg!
    let bounds ← modelDisplayExpr (← modelField model `bounds)
    let values ←
      if isEvent then
        let regions ← modelField model `regions
        let fields ← (#[← inferType plant, plant, ← modelField model `controller,
            ← modelField regions `eventRegion, ← modelField regions `outsideRegion])
          |>.mapM (m := MetaM) modelDisplayExpr
        fields.foldrM (fun field rest => mkAppM ``Prod.mk #[field, rest]) bounds
      else if isTimed then
        let fields ← (#[← inferType plant, plant, ← modelField model `controller,
            ← modelField model `maxDelay])
          |>.mapM (m := MetaM) modelDisplayExpr
        fields.foldrM (fun field rest => mkAppM ``Prod.mk #[field, rest]) bounds
      else if isParamEvent then
        let paramType := modelType.getArg! 0
        let regionsFn ← modelField model `regions
        let regionsPair ← withLocalDeclD `k paramType fun k => do
          let rk := (mkApp regionsFn k).headBeta
          let ev ← modelDisplayExpr (← modelField rk `eventRegion)
          let out ← modelDisplayExpr (← modelField rk `outsideRegion)
          mkLambdaFVars #[k] (← mkAppM ``Prod.mk #[ev, out])
        let fields ← (#[← inferType plant, plant, ← modelField model `update,
            ← modelField model `controller, regionsPair])
          |>.mapM (m := MetaM) modelDisplayExpr
        fields.foldrM (fun field rest => mkAppM ``Prod.mk #[field, rest]) bounds
      else
        let fields ← (#[← inferType plant, plant, ← modelField model `update,
            ← modelField model `controller, ← modelField model `maxDelay])
          |>.mapM (m := MetaM) modelDisplayExpr
        fields.foldrM (fun field rest => mkAppM ``Prod.mk #[field, rest]) bounds
    let display ← mkLambdaFVars params values
    let code ← PrettyPrinter.ppUsing display fun expr => do
      let term ← withOptions (fun opts => pp.proofs.set (displayOptions opts) false) do
        PrettyPrinter.delab expr
      let (binders, body) := match term with
        | `(fun $binders* => $body) => (binders, body)
        | _ => (#[], term)
      let plantName := mkIdent ((← getLCtx).getUnusedName `plant)
      let (plantType, plant, fields) ←
        if isEvent then
          let `(($plantType, $plant, $controller, $eventRegion, $outsideRegion, $bounds)) := body
            | throwError "could not render the event-triggered model"
          let regions ← `(structInstField| regions := {
            eventRegion := $eventRegion, outsideRegion := $outsideRegion })
          pure (plantType, plant, #[regions, ← `(structInstField| controller := $controller),
            ← `(structInstField| bounds := $bounds)])
        else if isTimed then
          let `(($plantType, $plant, $controller, $delay, $bounds)) := body
            | throwError "could not render the time-triggered model"
          pure (plantType, plant, #[← `(structInstField| maxDelay := $delay),
            ← `(structInstField| controller := $controller),
            ← `(structInstField| bounds := $bounds)])
        else if isParamEvent then
          let `(($plantType, $plant, $update, $controller, $regionsPair, $bounds)) := body
            | throwError "could not render the parameterized event-triggered model"
          let regions ← match regionsPair with
            | `(fun $k => ($eventRegion, $outsideRegion)) =>
              `(structInstField| regions := fun $k => {
                eventRegion := $eventRegion, outsideRegion := $outsideRegion })
            | _ => throwError "could not render the parameterized event regions"
          pure (plantType, plant, #[regions, ← `(structInstField| update := $update),
            ← `(structInstField| controller := $controller),
            ← `(structInstField| bounds := $bounds)])
        else
          let `(($plantType, $plant, $update, $controller, $delay, $bounds)) := body
            | throwError "could not render the parameterized time-triggered model"
          pure (plantType, plant, #[← `(structInstField| maxDelay := $delay),
            ← `(structInstField| update := $update),
            ← `(structInstField| controller := $controller),
            ← `(structInstField| bounds := $bounds)])
      let modelType := mkIdent (← unresolveNameGlobalAvoidingLocals structName)
      let fields := fields ++ defaultProofFields
      let model ← `(let $plantName : $plantType := $plant
        show $modelType $plantName from { $fields:structInstField,* })
      if binders.isEmpty then
        return modelDisplayTerm model
      return modelDisplayTerm (← `(fun $binders* => $model))
    let name ← unresolveNameGlobal modelName
    logInfoAt input m!"{name}\n{MessageData.ofFormat code}"

end CPSLib
