import CPSLib.Stdlib.Triggered

/-!
# `@[event_triggered]` and `@[time_triggered]` Attributes

Attributes that turn a readable imperative `do`-notation hybrid program directly into a certified
`EventModel` or `TimedModel`, plus an equality theorem connecting the user's `def` to `.program`.

Supported shapes:
- State-only loops (`let mut st := st` or `let mut (x, v) := (x, v)`) returning `st` or any custom
  struct `out st`.
- Full `(st, u, t)` loops (`let mut (st, u, t) := (st, u, t)`) returning `(st, u, t)` or any custom
  struct `out (st, u, t)`.

Each loop uses `let n ← choose ℕ` and `for _ in [:n]`. Evolutions start at `(st, 0)`
and the loop continues with the evolution result. The return expression is pure.

Optional arguments:
- `(plant := p)` — reuse a plant whose dynamics and domain agree with the source evolution.
- `(bounds := P)` — parameter bounds assumed for `controller_total` (defaults to `True`).

Generated declarations for `def foo ...`:
- `foo.model : EventModel ...` (or `TimedModel ...`), parameterized only by the model parameters
  (initial-state arguments are automatically excluded).
- `foo.eq_program` — proves equality with the generated program at the source loop's initial
  values. State-only loops project `Prod.fst` and custom returns apply their pure return map.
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
  have hIter : ∀ n : ℕ,
      Prod.fst <$> ForIn.forIn [:n] (st, u, t) (fun _ s => do
        let s' ← stepFull s
        return ForInStep.yield s') =
      ForIn.forIn [:n] st (fun _ s => do
        let s' ← stepState s
        return ForInStep.yield s') := by
    intro n
    induction n with
    | zero =>
      rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
      simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
        List.range'_zero, List.forIn_nil, map_pure]
    | succ n ih =>
      rw [forIn_range_succ stepFull, forIn_range_succ stepState, ← ih]
      funext sEnd
      apply propext
      change sEnd ∈ Prod.fst ''
          (⋃ mid ∈ SetM.run (ForIn.forIn [:n] (st, u, t) (fun _ s => do
            let s' ← stepFull s; return ForInStep.yield s')), SetM.run (stepFull mid)) ↔
        sEnd ∈ ⋃ midS ∈ Prod.fst ''
          SetM.run (ForIn.forIn [:n] (st, u, t) (fun _ s => do
            let s' ← stepFull s; return ForInStep.yield s')), SetM.run (stepState midS)
      simp only [Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨s', ⟨mid, hMid, hStep⟩, rfl⟩
        refine ⟨mid.1, ⟨mid, hMid, rfl⟩, ?_⟩
        change s'.1 ∈ ⋃ u' ∈ SetM.run (ctrl mid.1),
          ⋃ res ∈ SetM.run (dyn mid.1 u'), ({res.1} : Set S)
        change s' ∈ ⋃ u' ∈ SetM.run (ctrl mid.1),
          ⋃ res ∈ SetM.run (dyn mid.1 u'), ({(res.1, u', res.2)} : Set (S × U × ℝ)) at hStep
        simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hStep ⊢
        obtain ⟨u', hu', res, hres, rfl⟩ := hStep
        exact ⟨u', hu', res, hres, rfl⟩
      · rintro ⟨midS, ⟨mid, hMid, rfl⟩, hStep⟩
        change sEnd ∈ ⋃ u' ∈ SetM.run (ctrl mid.1),
          ⋃ res ∈ SetM.run (dyn mid.1 u'), ({res.1} : Set S) at hStep
        simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hStep
        obtain ⟨u', hu', res, hres, rfl⟩ := hStep
        refine ⟨(res.1, u', res.2), ⟨mid, hMid, ?_⟩, rfl⟩
        change (res.1, u', res.2) ∈ ⋃ u'' ∈ SetM.run (ctrl mid.1),
          ⋃ res' ∈ SetM.run (dyn mid.1 u''), ({(res'.1, u'', res'.2)} : Set (S × U × ℝ))
        simp only [Set.mem_iUnion, Set.mem_singleton_iff]
        exact ⟨u', hu', res, hres, rfl⟩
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
  simp only [hIter]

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
    let b := (mkApp (e.getArg! 5) (mkConst ``Unit.unit)).headBeta
    return some (a, b)
  else if e.isAppOfArity ``OrElse.orElse 4 then
    let a := e.getArg! 2
    let b := (mkApp (e.getArg! 3) (mkConst ``Unit.unit)).headBeta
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
  | [] => mkConst ``True
  | [x] => x
  | x :: xs => mkApp2 (mkConst ``And) x (rebuildAnd xs)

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
    if ← isDefEq timePart (mkConst ``CPSLib.Refinement.timeODE) then
      return dyn
    else
      throwError "expected second ODE component to be `timeODE`, got {timePart}"
  else
    throwError "expected product ODE `(dyn, timeODE)`, got {ode}"

/-- Run a tactic syntax to prove `goalType` in the current `MetaM` context. -/
private def proveByTactic (goalType : Expr) (tac : TSyntax `tactic) (errCtx : String) :
    MetaM Expr := do
  let proofStx ← `(by $tac:tactic)
  try
    let (proof, _) ← TermElabM.run (ctx := {}) (s := {}) <| withoutErrToSorry do
      let e ← elabTerm proofStx (some goalType)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    return proof
  catch e =>
    throwError "{errCtx}:\n{e.toMessageData}"

/-- Parse optional `(plant := ...)` and `(bounds := ...)` arguments on the attribute. -/
private def parseOpts (opts : Array Syntax) : MetaM (Option Syntax × Option Syntax) := do
  let mut plantStx : Option Syntax := none
  let mut boundsStx : Option Syntax := none
  for opt in opts do
    let key := opt[1].getId
    let val := opt[3]
    if key == `plant then
      plantStx := some val
    else if key == `bounds then
      boundsStx := some val
    else
      throwError "unknown option `{key}` (expected `plant` or `bounds`)"
  return (plantStx, boundsStx)

/-- Elaborate an optional `Syntax` term inside the current `MetaM` local context. -/
private def elabOptTerm (stx : Syntax) (expectedType? : Option Expr := none) : MetaM Expr := do
  let (e, _) ← TermElabM.run (ctx := {}) (s := {}) do
    let e ← elabTerm stx expectedType?
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  return e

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
  unless ← isDefEq chooseN (mkApp (mkConst ``CPSLib.choose [.zero]) (mkConst ``Nat)) do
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
    let expectedRange := mkApp4 (mkConst ``Std.Legacy.Range.mk) (mkNatLit 0) n (mkNatLit 1)
      (mkConst ``Nat.zero_lt_one)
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
  mkAppOptM ``OfNat.ofNat #[some (mkConst ``Real), some (mkNatLit 0), none]

private def checkEvolutionStart (start st : Expr) : MetaM Unit := do
  let expected ← mkAppM ``Prod.mk #[st, ← realZero]
  unless ← isDefEq start expected do
    throwError "expected evolution to start at `(st, 0)` with the current state, got {start}"

private def domainAt (domain stateWithClock : Expr) : MetaM Expr := do
  let body ← stripLetsAndMatches (mkApp domain stateWithClock).headBeta
  let (body, _) ← dsimp body (← Simp.mkContext)
  return body

/-- Extract `(stTy, ctrlTy, ctrlFn, evolveFn, isFullAcc)` from `stepFn : ℕ → Acc → SetM ...`. -/
private def extractStepParts (accTy stepFn : Expr) :
    MetaM (Expr × Expr × Expr × Expr × Bool) := do
  lambdaBoundedTelescope stepFn 2 fun stepVars stepBody => do
    if stepVars.size != 2 then
      throwError "expected `for _ in [:n] do` loop body"
    let accVar := stepVars[1]!
    let some (ctrlRaw, afterCtrl) ← matchBind? stepBody
      | throwError "expected controller step `u ← ...` inside `for` loop"
    lambdaBoundedTelescope afterCtrl 1 fun uVars afterU => do
      if uVars.size != 1 then
        throwError "expected control variable binder after controller step"
      let uVar := uVars[0]!
      let ctrlTy ← inferType uVar
      let some (evolveRaw, afterEv) ← matchBind? afterU
        | throwError "expected `evolve` step after controller inside `for` loop"
      let clockTy := Lean.mkConst ``Real
      let stTy ← mkFreshExprMVar (mkSort (.succ .zero))
      let evolutionTy ← mkAppM ``Prod #[stTy, clockTy]
      let expectedTy := mkApp (mkConst ``SetM [.zero]) evolutionTy
      unless ← isDefEq (← inferType evolveRaw) expectedTy do
        throwError "expected `evolve` to return a state and real clock"
      let stTy ← instantiateMVars stTy
      let ctrlClockTy ← mkAppM ``Prod #[ctrlTy, clockTy]
      let fullAccTy ← mkAppM ``Prod #[stTy, ctrlClockTy]
      let isFullAcc ← if ← isDefEq accTy stTy then pure false else do
        unless ← isDefEq accTy fullAccTy do
          throwError "expected the loop to carry state or `(state, control, clock)`"
        pure true
      let currentState := if isFullAcc then Expr.proj ``Prod 0 accVar else accVar
      let branches ← match ← matchOrElse? evolveRaw with
        | some (left, right) => pure #[left, right]
        | none => pure #[evolveRaw]
      for branch in branches do
        if let some (_, _, start) ← matchEvolve? branch then
          checkEvolutionStart start currentState
      withLocalDeclD `result (← instantiateMVars evolutionTy) fun result => do
        let nextState := Expr.proj ``Prod 0 result
        let next ← if isFullAcc then
          let ctrlClock ← mkAppM ``Prod.mk #[uVar, Expr.proj ``Prod 1 result]
          mkAppM ``Prod.mk #[nextState, ctrlClock]
        else pure nextState
        let expected ← mkPure (mkConst ``SetM [.zero]) (← mkAppM ``ForInStep.yield #[next])
        let actual ← stripLetsAndMatches (mkApp afterEv result).headBeta
        unless ← isDefEq actual expected do
          throwError "expected the loop to continue with the evolution result, got {actual}"
      withLocalDeclD `st stTy fun stVar => do
        let replaceAcc (e : Expr) : MetaM Expr := do
          let e :=
            if isFullAcc then
              e.replaceFVar accVar (mkApp4 (mkConst ``Prod.mk [.zero, .zero])
                stTy (mkApp2 (mkConst ``Prod [.zero, .zero]) ctrlTy clockTy)
                stVar (Expr.proj ``Prod 1 accVar))
            else e.replaceFVar accVar stVar
          let e ← if isFullAcc then pure (← dsimp e (← Simp.mkContext)).1 else pure e.headBeta
          if e.containsFVar stepVars[0]!.fvarId! then
            throwError "the controller and evolution must be independent of the loop index"
          if e.containsFVar accVar.fvarId! then
            throwError "the controller and evolution cannot depend on the previous control or clock"
          return e
        let ctrlBody ← replaceAcc ctrlRaw
        let evolveBody ← replaceAcc evolveRaw
        let ctrlFn ← mkLambdaFVars #[stVar] ctrlBody
        let evolveFn ← mkLambdaFVars #[stVar, uVar] evolveBody
        return (stTy, ctrlTy, ctrlFn, evolveFn, isFullAcc)

private def proveProgramEquivalence (sourceName modelName : Name) (goal : Expr)
    (projectionProof : Option Expr) : MetaM Expr := do
  let source := mkCIdent sourceName
  let model := mkCIdent modelName
  let error := "could not match the generated program to the original loop and return expression"
  if let some bridge := projectionProof then
    let name := (← getLCtx).getUnusedName `loopProjection
    withLocalDeclD name (← inferType bridge) fun h => do
      let proof ← proveByTactic goal (← `(tactic|
        simpa only [$source:ident, $model:ident, EventModel.program, TimedModel.program,
          inLoop, eventFlow, timedFlow, Prod.mk.eta, map_eq_pure_bind, bind_assoc, bind_pure,
          pure_bind, and_assoc, true_and, and_true] using $(mkIdent name))) error
      return mkApp (← mkLambdaFVars #[h] proof) bridge
  else
    proveByTactic goal (← `(tactic|
      first | rfl | simp only [$source:ident, $model:ident, EventModel.program,
        TimedModel.program, Prod.mk.eta, map_eq_pure_bind, bind_assoc, bind_pure, pure_bind,
        and_assoc, true_and, and_true])) error

private def mapProgram (f program : Expr) : MetaM Expr :=
  mkAppOptM ``Functor.map #[some (mkConst ``SetM [.zero]), none, none, none, some f, some program]

private def addProgramEquivalence (sourceName modelName : Name) (levels : List Name)
    (params : Array Expr) (model : Expr) (loop : LoopParts) (isFullAcc : Bool) : MetaM Unit := do
  let modelType ← whnf (← inferType model)
  let isEvent := modelType.isAppOf ``EventModel
  let plant := modelType.appArg!
  let ctrlTy := modelType.getArg! 1
  let addTheorem (extraParams : Array Expr) : MetaM Unit := do
    let (st, u, t) ← if isFullAcc then
      let rest := Expr.proj ``Prod 1 loop.initial
      pure (Expr.proj ``Prod 0 loop.initial, Expr.proj ``Prod 0 rest, Expr.proj ``Prod 1 rest)
    else
      pure (loop.initial, ← mkAppOptM ``Inhabited.default #[some ctrlTy, none], ← realZero)
    let programName := if isEvent then ``EventModel.program else ``TimedModel.program
    let program ← mkAppM programName #[model, st, u, t]
    let (run, projectionProof) ← if isFullAcc then pure (program, none) else do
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
      let ctrlClockTy ← mkAppM ``Prod #[ctrlTy, mkConst ``Real]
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
    let lhs := mkAppN (mkConst sourceName (levels.map Level.param)) params
    let goal ← mkEq lhs rhs
    let proof ← proveProgramEquivalence sourceName modelName goal projectionProof
    if proof.hasSorry then throwError "the generated program equivalence contains a sorry"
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
    (modelType modelValue : Expr) (loop : LoopParts) (isFullAcc : Bool) : MetaM Unit := do
  let modelParams ← collectNeededParams params #[modelType, modelValue]
  let modelName := sourceName ++ `model
  let savedEnv ← getEnv
  try
    -- Check both declarations before reporting success or keeping either one.
    withOptions (fun opts => Elab.async.set opts false) do
      addAndCompile (.defnDecl {
        name := modelName
        levelParams := levels
        type := ← mkForallFVars modelParams modelType
        value := ← mkLambdaFVars modelParams modelValue
        hints := .regular 0
        safety := .safe })
      enableRealizationsForConst modelName
      let model := mkAppN (mkConst modelName (levels.map Level.param)) modelParams
      addProgramEquivalence sourceName modelName levels params model loop isFullAcc
  catch e =>
    setEnv savedEnv
    throw e
  let attr := if modelType.isAppOf ``EventModel then "@[event_triggered]" else "@[time_triggered]"
  logInfo m!"{attr}: generated `{modelName}` and `{sourceName ++ `eq_program}`"

/-- Core implementation of `@[event_triggered]`. -/
private def addEventTriggered (declName : Name) (opts : Array Syntax) : MetaM Unit := do
  let (plantStx?, boundsStx?) ← parseOpts opts
  let info ← getConstInfoDefn declName
  lambdaTelescope info.value fun xs body => do
    let loop ← extractLoopParts body
    let (stTy, ctrlTy, ctrlFn, evolveFn, isFullAcc) ←
      extractStepParts loop.accumulatorType loop.step
    let suppliedPlant ← plantStx?.mapM fun stx => elabOptTerm stx
    let (dynFn, domFn, evRegFn, outRegFn, odeTy) ←
      withLocalDeclD `st stTy fun stVar =>
      withLocalDeclD `u ctrlTy fun uVar => do
        let evExpr := (mkApp2 evolveFn stVar uVar).headBeta
        let some (ev1, ev2) ← matchOrElse? evExpr
          | throwError "@[event_triggered]: expected `evolve ... <|> evolve ...` in loop body"
        let some (ode1, dom1, _) ← matchEvolve? ev1
          | throwError "@[event_triggered]: left branch of `<|>` must be `evolve ...`"
        let some (ode2, dom2, _) ← matchEvolve? ev2
          | throwError "@[event_triggered]: right branch of `<|>` must be `evolve ...`"
        let dyn1 ← extractOdeDyn ode1
        let dyn2 ← extractOdeDyn ode2
        if !(← isDefEq dyn1 dyn2) then
          throwError "@[event_triggered]: ODEs in the two `<|>` branches must match:\n\
            left:  {dyn1}\nright: {dyn2}"
        let odeTy ← inferType dyn1
        let dynFn ← mkLambdaFVars #[uVar] dyn1
        withLocalDeclD `t (mkConst ``Real) fun tVar => do
          let stT := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) stTy (mkConst ``Real)
            stVar tVar
          let d1 ← domainAt dom1 stT
          let d2 ← domainAt dom2 stT
          if d1.containsFVar tVar.fvarId! || d2.containsFVar tVar.fvarId! then
            throwError "@[event_triggered]: event-triggered domains must not depend on clock `t`"
          let (evBody, outBody, domBody) ←
            match suppliedPlant with
            | some plantE =>
              let pDom ← mkProjection plantE `domain
              let pDomSt := (mkApp pDom stVar).headBeta
              let pDyn ← mkProjection plantE `dynamics
              if !(← isDefEq pDyn dynFn) then
                throwError "@[event_triggered]: supplied `plant.dynamics` does not match ODE"
              let stripDom (d : Expr) : MetaM Expr := do
                if d.isAppOfArity ``And 2 then
                  if ← isDefEq (d.getArg! 1) pDomSt then
                    return d.getArg! 0
                return d
              pure (← stripDom d1, ← stripDom d2, pDomSt)
            | none =>
              let (p1, p2, common) ← splitCommonSuffix (flattenAnd d1) (flattenAnd d2)
              pure (rebuildAnd p1, rebuildAnd p2, rebuildAnd common)
          let evRegFn ← mkLambdaFVars #[stVar] evBody
          let outRegFn ← mkLambdaFVars #[stVar] outBody
          let domFn ← mkLambdaFVars #[stVar] domBody
          return (dynFn, domFn, evRegFn, outRegFn, odeTy)
    let plantExpr ←
      match suppliedPlant with
      | some plant => pure plant
      | none =>
        pure (mkApp5 (mkConst ``CPSLib.Plant.mk) stTy ctrlTy odeTy dynFn domFn)
    let boundsExpr ←
      match boundsStx? with
      | some bStx => elabOptTerm bStx (some (mkSort Level.zero))
      | none => pure (mkConst ``True)
    let topInst ← synthInstance (mkApp (mkConst ``TopologicalSpace [Level.zero]) stTy)
    -- Prove `IsClosed {s | evRegFn s}` via `event_closed`.
    let evSet := mkApp2 (mkConst ``setOf [Level.zero]) stTy evRegFn
    let closedGoal := mkApp3 (mkConst ``IsClosed [Level.zero]) stTy topInst evSet
    let closedProof ← proveByTactic closedGoal (← `(tactic| event_closed))
      "@[event_triggered]: failed to prove `eventRegion` is closed (use `≤`, not `<`)"
    -- Prove `∀ st, closedComplement evRegFn st → outRegFn st` via `event_outside_covers`.
    let coversGoal ← withLocalDeclD `st stTy fun stVar => do
      let cc := mkApp4 (mkConst ``CPSLib.closedComplement) stTy topInst evRegFn stVar
      let outSt := (mkApp outRegFn stVar).headBeta
      mkForallFVars #[stVar] (← mkArrow cc outSt)
    let coversProof ← proveByTactic coversGoal
      (← `(tactic| (unfold CPSLib.closedComplement; event_outside_covers)))
      "@[event_triggered]: failed to prove `outsideRegion` covers `closedComplement eventRegion`"
    let regionsExpr := mkApp6 (mkConst ``CPSLib.EventRegions.mk)
      stTy topInst evRegFn closedProof outRegFn coversProof
    -- Prove `bounds → ∀ st, plant.domain st → (SetM.run (ctrlFn st)).Nonempty`.
    let totalGoal ← withLocalDeclD `_hb boundsExpr fun hb =>
      withLocalDeclD `st stTy fun stVar => do
        let pDomSt := (mkApp domFn stVar).headBeta
        withLocalDeclD `_hd pDomSt fun hd => do
          let runCtrl := mkApp2 (mkConst ``SetM.run [Level.zero]) ctrlTy
            (mkApp ctrlFn stVar).headBeta
          let neGoal := mkApp2 (mkConst ``Set.Nonempty [Level.zero]) ctrlTy runCtrl
          mkForallFVars #[hb, stVar, hd] neGoal
    let totalProof ← proveByTactic totalGoal (← `(tactic| controller_total))
      "@[event_triggered]: failed to prove controller totality \
       (supply `(bounds := ...)` or add a fallback)"
    let modelVal := mkApp9 (mkConst ``CPSLib.EventModel.mk)
      stTy ctrlTy odeTy topInst plantExpr regionsExpr ctrlFn boundsExpr totalProof
    let modelTy := mkApp5 (mkConst ``CPSLib.EventModel) stTy ctrlTy odeTy topInst plantExpr
    addTriggeredModel declName info.levelParams xs modelTy modelVal loop isFullAcc

/-- Core implementation of `@[time_triggered]`. -/
private def addTimeTriggered (declName : Name) (opts : Array Syntax) : MetaM Unit := do
  let (plantStx?, boundsStx?) ← parseOpts opts
  let info ← getConstInfoDefn declName
  lambdaTelescope info.value fun xs body => do
    let loop ← extractLoopParts body
    let (stTy, ctrlTy, ctrlFn, evolveFn, isFullAcc) ←
      extractStepParts loop.accumulatorType loop.step
    let (dynFn, domFn, maxDelayExpr, odeTy) ←
      withLocalDeclD `st stTy fun stVar =>
      withLocalDeclD `u ctrlTy fun uVar => do
        let evExpr := (mkApp2 evolveFn stVar uVar).headBeta
        let some (ode1, dom1, _) ← matchEvolve? evExpr
          | throwError "@[time_triggered]: expected single `evolve ...` in loop body"
        let dyn1 ← extractOdeDyn ode1
        let odeTy ← inferType dyn1
        let dynFn ← mkLambdaFVars #[uVar] dyn1
        withLocalDeclD `t (mkConst ``Real) fun tVar => do
          let stT := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) stTy (mkConst ``Real)
            stVar tVar
          let d1 ← domainAt dom1 stT
          let (clockBound, domBody) ←
            if d1.isAppOfArity ``And 2 then
              pure (d1.getArg! 0, d1.getArg! 1)
            else
              pure (d1, mkConst ``True)
          if domBody.containsFVar tVar.fvarId! then
            throwError "@[time_triggered]: the plant domain must be independent of the clock"
          -- Expect `t ≤ (maxDelay : ℝ)` where `maxDelay : PosReal`.
          if !(clockBound.isAppOfArity ``LE.le 4) then
            throwError "@[time_triggered]: expected clock bound `t ≤ maxDelay`, got {clockBound}"
          let lhs := clockBound.getArg! 2
          let rhs := clockBound.getArg! 3
          if !(← isDefEq lhs tVar) then
            throwError "@[time_triggered]: expected `t ≤ maxDelay`, got {clockBound}"
          let maxDelayExpr ←
            if rhs.isAppOfArity ``Subtype.val 3 then
              let inner := rhs.getArg! 2
              let innerTy ← inferType inner
              if ← isDefEq innerTy (mkConst ``CPSLib.PosReal) then
                pure inner
              else
                throwError "@[time_triggered]: delay bound must have type `PosReal`, got {innerTy}"
            else
              throwError "@[time_triggered]: delay bound must be a `PosReal` (got {rhs})"
          let domFn ← mkLambdaFVars #[stVar] domBody
          return (dynFn, domFn, maxDelayExpr, odeTy)
    let plantExpr ←
      match plantStx? with
      | some pStx =>
        let plant ← elabOptTerm pStx
        unless ← isDefEq (← mkProjection plant `dynamics) dynFn do
          throwError "@[time_triggered]: supplied `plant.dynamics` does not match the ODE"
        unless ← isDefEq (← mkProjection plant `domain) domFn do
          throwError "@[time_triggered]: supplied `plant.domain` does not match the evolution \
            domain after removing the clock bound"
        pure plant
      | none =>
        pure (mkApp5 (mkConst ``CPSLib.Plant.mk) stTy ctrlTy odeTy dynFn domFn)
    let plantDomain ← mkProjection plantExpr `domain
    let boundsExpr ←
      match boundsStx? with
      | some bStx => elabOptTerm bStx (some (mkSort Level.zero))
      | none => pure (mkConst ``True)
    -- Abstract `ctrlFn` over `delay : PosReal` (if `maxDelayExpr` is an fvar, replace it).
    let timedCtrlFn ← withLocalDeclD `delay (mkConst ``CPSLib.PosReal) fun dVar => do
      let bodyCtrl :=
        if maxDelayExpr.isFVar then
          ctrlFn.replaceFVar maxDelayExpr dVar
        else
          ctrlFn
      mkLambdaFVars #[dVar] bodyCtrl
    let totalGoal ← withLocalDeclD `_hb boundsExpr fun hb =>
      withLocalDeclD `st stTy fun stVar => do
        let pDomSt := mkApp plantDomain stVar
        withLocalDeclD `_hd pDomSt fun hd => do
          let runCtrl := mkApp2 (mkConst ``SetM.run [Level.zero]) ctrlTy
            (mkApp2 timedCtrlFn maxDelayExpr stVar).headBeta
          let neGoal := mkApp2 (mkConst ``Set.Nonempty [Level.zero]) ctrlTy runCtrl
          mkForallFVars #[hb, stVar, hd] neGoal
    let totalProof ← proveByTactic totalGoal (← `(tactic| controller_total))
      "@[time_triggered]: failed to prove controller totality \
       (supply `(bounds := ...)` or add a fallback)"
    let modelVal := mkApp8 (mkConst ``CPSLib.TimedModel.mk)
      stTy ctrlTy odeTy plantExpr maxDelayExpr timedCtrlFn boundsExpr totalProof
    let modelTy := mkApp4 (mkConst ``CPSLib.TimedModel) stTy ctrlTy odeTy plantExpr
    addTriggeredModel declName info.levelParams xs modelTy modelVal loop isFullAcc

syntax triggeredOpt := "(" ident " := " term ")"
syntax (name := eventTriggeredAttr) "event_triggered" (ppSpace triggeredOpt)* : attr
syntax (name := timeTriggeredAttr) "time_triggered" (ppSpace triggeredOpt)* : attr

initialize registerBuiltinAttribute {
  name := `eventTriggeredAttr
  descr := "Generate an EventModel and an equivalence theorem for an event-triggered program."
  applicationTime := .afterCompilation
  add := fun declName stx _ => do
    let opts := stx[1].getArgs
    discard <| MetaM.run' (addEventTriggered declName opts)
}

initialize registerBuiltinAttribute {
  name := `timeTriggeredAttr
  descr := "Generate a TimedModel and an equivalence theorem for a time-triggered program."
  applicationTime := .afterCompilation
  add := fun declName stx _ => do
    let opts := stx[1].getArgs
    discard <| MetaM.run' (addTimeTriggered declName opts)
}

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

/-- Print the program of an `EventModel`, `TimedModel`, `ParamEventModel`, or `ParamTimedModel`
as imperative Lean code. The argument can also be a function returning a model, for example
`#show_hp fun A B f l => llcEvent A B f l`. -/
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
    if isEvent || isTimed then
      let stateType := modelType.getArg! 0
      let controlType := modelType.getArg! 1
      -- Delaborate the fields and program inputs together to keep binder names consistent.
      let display ← withLocalDeclsDND #[(`st, stateType), (`u, controlType), (`t, mkConst ``Real)]
          fun args => do
        let values ← mkAppM ``Prod.mk #[args[1]!, args[2]!]
        let values ← mkAppM ``Prod.mk #[args[0]!, values]
        let values ← mkAppM ``Prod.mk #[plant, values]
        let values ← mkAppM ``Prod.mk #[model, values]
        mkLambdaFVars (params ++ args) values
      let code ← PrettyPrinter.ppUsing display fun expr => do
        let term ← withOptions displayOptions (PrettyPrinter.delab expr)
        let `(fun $binders* => ($model, $plant, $state, $control, $clock)) := term
          | throwError "could not render the model and its program arguments"
        let choose := mkIdent (← unresolveNameGlobalAvoidingLocals ``CPSLib.choose)
        let evolve := mkIdent (← unresolveNameGlobalAvoidingLocals ``CPSLib.evolve)
        let timeODE := mkIdent (← unresolveNameGlobalAvoidingLocals ``Refinement.timeODE)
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
          #[(`k, paramType), (`st, stateType), (`u, controlType), (`t, mkConst ``Real)]
          fun args => do
        let values ← mkAppM ``Prod.mk #[args[2]!, args[3]!]
        let values ← mkAppM ``Prod.mk #[args[1]!, values]
        let values ← mkAppM ``Prod.mk #[args[0]!, values]
        let values ← mkAppM ``Prod.mk #[plant, values]
        let values ← mkAppM ``Prod.mk #[model, values]
        mkLambdaFVars (params ++ args) values
      let code ← PrettyPrinter.ppUsing display fun expr => do
        let term ← withOptions displayOptions (PrettyPrinter.delab expr)
        let `(fun $binders* => ($model, $plant, $param, $state, $control, $clock)) := term
          | throwError "could not render the model and its program arguments"
        let choose := mkIdent (← unresolveNameGlobalAvoidingLocals ``CPSLib.choose)
        let evolve := mkIdent (← unresolveNameGlobalAvoidingLocals ``CPSLib.evolve)
        let timeODE := mkIdent (← unresolveNameGlobalAvoidingLocals ``Refinement.timeODE)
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

private def modelField (value : Expr) (field : Name) : MetaM Expr := do
  let projection ← mkProjection value field
  let some info ← getProjectionFnInfo? projection.getAppFn.constName!
    | return projection
  return (← project? value info.i).getD projection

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
/-- Print the model generated for a program by `@[event_triggered]` or `@[time_triggered]`.
For example, `#show_model llcTimedHP` displays `llcTimedHP.model` and its plant.
The `total` field is displayed with its default proof tactic. -/
elab "#show_model " input:ident : command => Command.runTermElabM fun _ => do
  let modelName := (← realizeGlobalConstNoOverloadWithInfo input) ++ `model
  unless (← getEnv).contains modelName do
    throwErrorAt input "no generated model; use `@[event_triggered]` or `@[time_triggered]`"
  let info ← getConstInfoDefn modelName
  lambdaTelescope info.value fun params model => do
    let modelType ← whnf (← inferType model)
    let isEvent := modelType.isAppOfArity ``EventModel 5
    unless isEvent || modelType.isAppOfArity ``TimedModel 4 do
      throwErrorAt input "expected an EventModel or TimedModel, got {modelType}"
    let env ← getEnv
    let structName := modelType.getAppFn.constName!
    let defaultProofFields ← (getStructureFields env structName).filterMapM fun field => do
      let some tacticDecl := getAutoParamFnForField? env structName field | return none
      unless ← isProp (← inferType (← mkProjection model field)) do return none
      let tactic ← ofExcept <| evalSyntaxConstant env (← getOptions) tacticDecl
      let tactic : TSyntax ``Parser.Tactic.tacticSeq := ⟨tactic⟩
      some <$> `(structInstField| $(mkIdent field):ident := by $tactic)
    let plant := modelType.appArg!
    let triggerFields ← if isEvent then
      let regions ← modelField model `regions
      pure #[← modelField regions `eventRegion, ← modelField regions `outsideRegion]
    else
      pure #[← modelField model `maxDelay]
    let fields ← (#[← inferType plant, plant, ← modelField model `controller] ++ triggerFields)
      |>.mapM (m := MetaM) modelDisplayExpr
    let bounds ← modelDisplayExpr (← modelField model `bounds)
    -- Delaborate the fields under one lambda so their parameter names agree.
    let values ← fields.foldrM (fun field rest => mkAppM ``Prod.mk #[field, rest]) bounds
    let display ← mkLambdaFVars params values
    let code ← PrettyPrinter.ppUsing display fun expr => do
      let term ← withOptions (fun opts => pp.proofs.set (displayOptions opts) false) do
        PrettyPrinter.delab expr
      let (binders, body) := match term with
        | `(fun $binders* => $body) => (binders, body)
        | _ => (#[], term)
      let plantName := mkIdent ((← getLCtx).getUnusedName `plant)
      let (plantType, plant, fields) ← if isEvent then
        let `(($plantType, $plant, $controller, $eventRegion, $outsideRegion, $bounds)) := body
          | throwError "could not render the event-triggered model"
        let regions ← `(structInstField| regions := {
          eventRegion := $eventRegion, outsideRegion := $outsideRegion })
        pure (plantType, plant, #[regions, ← `(structInstField| controller := $controller),
          ← `(structInstField| bounds := $bounds)])
      else
        let `(($plantType, $plant, $controller, $delay, $bounds)) := body
          | throwError "could not render the time-triggered model"
        pure (plantType, plant, #[← `(structInstField| maxDelay := $delay),
          ← `(structInstField| controller := $controller), ← `(structInstField| bounds := $bounds)])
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
