import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import CPSLib.Stdlib.SetMFacts
import CPSLib.Stdlib.Helpers

/-!
# Tactics for the obligations of a model

A model of `CPSLib.Stdlib.Models` has proof fields next to its data: its regions are closed and
cover the domain, its controller always has an answer, its environment can leave the context as it
is. Each field has one of these tactics as its default, so a model states only its data when the
default finds the proof.

- `event_closed`: proves `IsClosed {s | P s}` for predicates built from `≤`, `≥`, `=`, `∧`,
  `∨`, `∀`, `→`, `True`, `False`, and `closure`, using `fun_prop` for continuity.
- `covers_whole`: proves `∀ k s, domain k s → event k s ∨ beyond k s`, either directly (when
  `beyond` is the closed complement of `event`) or by showing `beyond k s` where `event k s`
  fails.
- `regions_cover`: proves `∀ e k s, domain k s → ∃ i, regions e i k s` when the regions of an
  event are an enumeration: the disjunction of the regions holds, by arithmetic.
- `controller_total`: proves `∀ k c s t, (SetM.run (controller k c s t)).Nonempty`
  compositionally over imperative `SetM` controllers (`pure`, `choose`, `chooseFrom`, `<|>`,
  `ensure`, `abort`, `if`, `unless`, `for`, `do`/`>>=`, and controllers that call controllers).
- `environment_stays`: proves `∀ k s, k ∈ SetM.run (environment k s)` by following one run of
  the environment that leaves the context as it is.
- `controller_refines`: proves `∀ st, domain st → inv st → SetM.run (c₁ st) ⊆ SetM.run (c₂ st)`
  compositionally over imperative `SetM` controllers.

`controller_total` and `environment_stays` have to give values: the value a `choose` picks, the
branch of `<|>` that runs, how often a loop repeats. A value from an enumeration (`choose Bool`)
is tried value by value. Any other value is left open, and the first test that determines it
fixes it: an equation, a hypothesis in scope, or an end of an interval `lo ≤ x ∧ x ≤ hi`. Later
tests are then checked for that value, with the facts in scope. A proof that needs a value no
single test determines is written by hand.

The facts that the tactics apply are in the library, so that hand proofs can use them too: about
`SetM` programs (`nonempty_*`, `mem_*`, `subset_*`, and the normal forms of tests) in
`CPSLib.Stdlib.SetMFacts`, and about closed sets (`isClosed_and` and the others) in
`CPSLib.Stdlib.Helpers`.
-/

namespace CPSLib.ModelObligations

/-- Coverage of the event region and the region beyond it, for every event, from either one
holding. -/
theorem covers_events_beyond {E K S : Type*} {Ev O : E → K → S → Prop} {d : K → S → Prop}
    (h : ∀ e k s, d k s → Ev e k s ∨ O e k s) :
    ∀ e k s, d k s → ∃ b : Bool, if b = true then Ev e k s else O e k s :=
  fun e k s hs => (h e k s hs).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)

open Lean Elab Tactic Meta in
/-- Unfold the project's predicates and plants in the goal, so that `event_closed` sees what they
are defined as: every definition from a `CPSLib` module or the current file whose result is a
proposition (e.g. an event region `llcEventRegion B f l`) or a plant (e.g. `llcPlant f l` in
`(llcPlant f l).domain k s`). Library definitions such as `IsClosed` are left alone. Fails if
there is nothing to unfold. -/
elab "unfold_model_defs" : tactic => do
  let env ← getEnv
  let target ← instantiateMVars (← getMainTarget)
  let mut names : Array Name := #[]
  for n in target.getUsedConstants do
    let some (.defnInfo d) := env.find? n | continue
    if (← isProjectionFn n) then continue
    let ours := match ← findModuleOf? n with
      | none => true
      | some m => (`CPSLib).isPrefixOf m
    unless ours do continue
    let body := d.type.getForallBody
    if body.isProp || body.isAppOf `CPSLib.Plant then names := names.push n
  if names.isEmpty then throwError "unfold_model_defs: no predicate or plant to unfold"
  for n in names do
    try evalTactic (← `(tactic| simp only [$(mkIdent n):ident])) catch _ => pure ()

/-- Prove `IsClosed {s | P s}` for closed algebraic/logical event regions. The project's predicates
and plants are unfolded first, so the default closedness proof of `TriggeredModel` works for
named regions and concrete plants. -/
macro "event_closed" : tactic =>
  `(tactic| (
    try unfold_model_defs
    try dsimp only
    repeat' first
      | exact CPSLib.isClosed_true
      | exact CPSLib.isClosed_false
      | exact isClosed_closure
      | exact isClosed_closure.preimage continuous_fst
      | with_reducible apply CPSLib.isClosed_and
      | with_reducible apply CPSLib.isClosed_or
      | (with_reducible apply CPSLib.isClosed_forall; intro _)
      | (apply isClosed_le <;> fun_prop)
      | (apply CPSLib.isClosed_ge <;> fun_prop)
      | (apply isClosed_eq <;> fun_prop)
  ))

/-- Prove `∀ k, IsClosed {s | P k s}` for the regions of every context: by `event_closed` for all
contexts at once, or else context by context for regions defined by cases on the context. -/
macro "regions_closed" : tactic =>
  `(tactic| first
    | (intro _; event_closed; done)
    | (intro k; cases k <;> (event_closed; done)))

/-- Prove `∀ k s, domain k s → event k s ∨ beyond k s`: directly when `beyond` is the closed
complement of `event`, or else by showing `beyond k s` from `¬ event k s` and the domain. -/
macro "covers_whole" : tactic =>
  `(tactic| (
    intro _ s hs
    first
      | exact (em _).imp_right fun h => subset_closure h
      | (refine (em _).imp_right fun h => ?_
         revert hs h
         try unfold_model_defs
         intro hs h
         try dsimp only at h hs ⊢
         try push Not at h
         all_goals first
           | grind
           | linarith)))

open Lean Meta in
/-- The values of an enumeration: an inductive type whose constructors take no arguments (`Bool`,
`inductive Zone | low | gate | high`). `none` for every other type. -/
def enumValues? (T : Expr) : MetaM (Option (Array Expr)) := do
  let T ← whnf T
  let .const typeName us := T.getAppFn | return none
  let some (.inductInfo info) := (← getEnv).find? typeName | return none
  let params := T.getAppArgs
  unless params.size == info.numParams && !info.ctors.isEmpty do return none
  let mut values : Array Expr := #[]
  for c in info.ctors do
    unless (← getConstInfoCtor c).numFields == 0 do return none
    values := values.push (mkAppN (mkConst c us) params)
  return some values

open Lean Meta Elab Tactic in
/-- Turn `∃ i : T, P i` into `P c₁ ∨ … ∨ P cₙ`, where `c₁, …, cₙ` are the values of the
enumeration `T`. Fails when `T` is not known to be one, as for `Region e` before a case split on
`e`. -/
elab "exists_enum_cases" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless target.isAppOfArity ``Exists 2 do
    throwError "exists_enum_cases: the goal is not `∃ i, _`"
  let T := target.getArg! 0
  let P := target.getArg! 1
  let some ctors ← enumValues? T
    | throwError "exists_enum_cases: {T} is not an enumeration"
  let props := ctors.map fun c => (mkApp P c).headBeta
  let disjFrom (i : Nat) : Expr :=
    let ps := props.extract i props.size
    ps.pop.foldr (fun p acc => mkOr p acc) ps.back!
  let newGoal ← mkFreshExprSyntheticOpaqueMVar (disjFrom 0) (← goal.getTag)
  -- `proof : disjFrom i → target`, from the last constructor to the first
  let intro (i : Nat) : MetaM Expr :=
    withLocalDeclD `h props[i]! fun x => do
      mkLambdaFVars #[x] (← mkAppOptM ``Exists.intro #[T, P, ctors[i]!, x])
  let mut proof ← intro (ctors.size - 1)
  for j in [1:ctors.size] do
    let i := ctors.size - 1 - j
    let left ← intro i
    proof ← withLocalDeclD `h (disjFrom i) fun x => do
      mkLambdaFVars #[x]
        (← mkAppOptM ``Or.elim #[props[i]!, disjFrom (i + 1), target, x, left, proof])
  goal.assign (mkApp proof newGoal).headBeta
  replaceMainGoal [newGoal.mvarId!]

/-- Prove `domain k s → ∃ i, regions e i k s` for one event `e` whose regions are an enumeration:
one of the regions holds. The predicates are unfolded and the disjunction is decided by
arithmetic. -/
macro "regions_cover_event" : tactic =>
  `(tactic| (
    intro hs
    exists_enum_cases
    revert hs
    try unfold_model_defs
    intro hs
    try dsimp only at hs ⊢
    first
      | done
      | grind
      | (by_contra h; push Not at h; first | linarith | grind)))

/-- Prove `∀ e k s, domain k s → ∃ i, regions e i k s`: the regions of every event cover the
plant's domain. For all events at once, or else event by event when the regions of an event
depend on it. -/
macro "regions_cover" : tactic =>
  `(tactic| first
    | (intro _ _ _; regions_cover_event; done)
    | (intro e; cases e <;> (intro _ _; regions_cover_event; done))
    -- again, so that a failure reports the plain goal
    | (intro _ _ _; regions_cover_event))

/-! ### Controller totality tactic -/

open Lean Meta Elab Tactic in
/-- Reduce the leading `bounds` hypothesis (e.g. `e.bounds`) in `bounds → ...` via `whnf`. -/
elab "whnf_bounds_goal" : tactic => do
  let goal ← getMainGoal
  let target ← goal.getType
  if let .forallE n dom body bi := target then
    if !body.hasLooseBVars then
      let dom' ← whnf dom
      if dom' != dom then
        let newTarget := .forallE n dom' body bi
        let newGoal ← goal.replaceTargetDefEq newTarget
        replaceMainGoal [newGoal]

open Lean Meta Elab Tactic in
/-- Repeatedly unfold non-primitive `SetM` head definitions and structure projections
without unfolding `SetM` primitives (`pure`, `orElse`, `chooseFrom`, `ensure`, etc.). The head of
`have x := v; prog` is the head of `prog`, and the head of `p >>= f` is the head of `p`, so a
controller that calls a controller is unfolded as well. An `if` whose condition evaluates to
true or false is its branch. -/
private partial def reduceSetMHead (prog : Expr) : MetaM (Option Expr) := do
  let primitives : List Name :=
    [``Pure.pure, ``OrElse.orElse, ``HOrElse.hOrElse, ``ForIn.forIn, ``CPSLib.choose,
     ``CPSLib.chooseFrom, ``CPSLib.ensure, ``CPSLib.abort, ``ite, ``dite]
  let rec go (e : Expr) (changed : Bool) : MetaM (Option Expr) := do
    let e := e.consumeMData.headBeta
    let fn := e.getAppFn.consumeMData
    match fn with
    | .letE _ _ v b _ => go (mkAppN (b.instantiate1 v) e.getAppArgs) true
    | .proj _ _ _ =>
      if let some fn' ← reduceProj? fn then
        go (mkAppN fn' e.getAppArgs) true
      else
        return if changed then some e else none
    | .const declName _ =>
      -- an `if` whose condition is decided by evaluation (`if false = true then … else …`,
      -- after a value was chosen) takes its branch
      if (declName == ``ite || declName == ``dite) && e.getAppNumArgs ≥ 5 then
        let cond := e.getArg! 1
        let inst := e.getArg! 2
        let rest := e.getAppArgs.extract 5 e.getAppNumArgs
        let decided ← whnf (← mkAppOptM ``Decidable.decide #[cond, inst])
        if decided.isConstOf ``Bool.true then
          let t := e.getArg! 3
          if declName == ``ite then return ← go (mkAppN t rest) true
          let h ← mkAppOptM ``of_decide_eq_true #[cond, inst, ← mkEqRefl (mkConst ``Bool.true)]
          return ← go (mkAppN (mkApp t h) rest) true
        if decided.isConstOf ``Bool.false then
          let f := e.getArg! 4
          if declName == ``ite then return ← go (mkAppN f rest) true
          let h ← mkAppOptM ``of_decide_eq_false #[cond, inst, ← mkEqRefl (mkConst ``Bool.false)]
          return ← go (mkAppN (mkApp f h) rest) true
      if declName ∈ primitives then
        return if changed then some e else none
      if declName == ``Bind.bind && e.getAppNumArgs == 6 then
        if let some p' ← go (e.getArg! 4) false then
          return some (e.setArg 4 p')
        return if changed then some e else none
      -- `S.casesOn` of a structure (a pattern `fun (x, v) => …` or `fun ⟨x, v⟩ => …`): pass
      -- the fields to the continuation as projections.
      let env ← getEnv
      if isCasesOnRecursor env declName then
        if let some info := getStructureInfo? env declName.getPrefix then
          let numParams := (← getConstInfoInduct declName.getPrefix).numParams
          if e.getAppNumArgs == numParams + 3 then
            let scrut := e.getArg! (numParams + 1)
            let cont := e.getArg! (numParams + 2)
            let fields := (List.range info.fieldNames.size).toArray.map fun i =>
              Expr.proj declName.getPrefix i scrut
            return ← go (mkAppN cont fields) true
      match ← reduceMatcher? e with
      | .reduced e' => return ← go e' true
      | _ =>
        if let some mApp ← matchMatcherApp? e then
          if mApp.alts.size == 1 then
            if let some e' ← unfoldDefinition? e then
              return ← go e' true
      if let some projInfo ← getProjectionFnInfo? declName then
        if projInfo.numParams < e.getAppNumArgs then
          let args := e.getAppArgs
          let structVal ← whnf args[projInfo.numParams]!
          if let some val ← project? structVal projInfo.i then
            let rest := args.extract (projInfo.numParams + 1) args.size
            return ← go (mkAppN val rest) true
      if let some e' ← unfoldDefinition? e then
        go e' true
      else
        return if changed then some e else none
    | _ =>
      return if changed then some e else none
  go prog false

open Lean Meta Elab Tactic in
/-- Unfold a user-defined controller `def` at the head of `(SetM.run prog).Nonempty` or
`x ∈ SetM.run prog`. -/
elab "unfold_setm_head" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let reduceRun (runApp : Expr) : MetaM (Option Expr) := do
    if runApp.isAppOfArity ``SetM.run 2 then
      if let some prog' ← reduceSetMHead runApp.appArg! then
        return some (mkApp runApp.appFn! prog')
    return none
  if target.isAppOfArity ``Set.Nonempty 2 then
    if let some arg' ← reduceRun target.appArg! then
      replaceMainGoal [← goal.replaceTargetDefEq (mkApp target.appFn! arg')]
  else if target.isAppOfArity ``Membership.mem 5 then
    if let some arg' ← reduceRun (target.getArg! 3) then
      replaceMainGoal [← goal.replaceTargetDefEq (target.setArg 3 arg')]

open Lean Meta Elab Tactic in
/-- Succeeds when the goal is `x ∈ SetM.run prog`. -/
elab "guard_setm_mem" : tactic => withMainContext do
  let target := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let isMem := target.isAppOfArity ``Membership.mem 5
  unless isMem && (target.getArg! 3).isAppOfArity ``SetM.run 2 do
    throwError "the goal is not a membership in the runs of a `SetM` program"

open Lean Meta Elab Tactic in
/-- Succeeds when the goal has no open value left: arithmetic decision procedures are tried only
on such goals. -/
elab "guard_no_open_value" : tactic => withMainContext do
  let target ← instantiateMVars (← (← getMainGoal).getType)
  if target.hasExprMVar then throwError "the goal has an open value"

/-- `apply_shape e`: `apply e` when the goal has the shape of `e` as it is written, without
unfolding definitions to make it fit. A rule for one `SetM` primitive must not be tried, at the
cost of unfolding the program, on a goal about another. -/
macro "apply_shape " e:term : tactic => `(tactic| with_reducible apply $e)

open Lean Meta Elab Tactic in
/-- `apply_witness e with [t₁, …, tₙ]`: `apply_shape e`, where `e` has `n` hypotheses and a
witness (the value chosen by `choose`, the intermediate result of `>>=`).
- A witness from an enumeration (`choose Bool`) is tried value by value.
- Any other witness is left open while `t₁, …, tₙ` close the hypotheses in order, so the first
  condition that determines it fixes it. A witness that no condition determines gets a default. -/
elab "apply_witness " e:term " with " "[" ts:tactic,* "]" : tactic => withMainContext do
  let goal ← getMainGoal
  let rest := (← getGoals).tail
  let val ← elabTermForApply e
  let news ← withReducible <| goal.apply val { newGoals := .nonDependentFirst }
  let mut hyps : Array MVarId := #[]
  let mut witnesses : Array MVarId := #[]
  for g in news do
    if ← isProp (← g.getType) then hyps := hyps.push g else witnesses := witnesses.push g
  let ts := ts.getElems
  unless hyps.size == ts.size do
    throwError "apply_witness: {hyps.size} hypotheses, but {ts.size} tactics"
  let closeHyps : TacticM Unit := do
    for g in hyps, t in ts do
      unless ← g.isAssigned do
        setGoals [g]
        evalTactic t
        unless (← getUnsolvedGoals).isEmpty do
          throwError "apply_witness: the tactic did not close its hypothesis"
    for w in witnesses do
      unless ← w.isAssigned do
        setGoals [w]
        evalTactic (← `(tactic| first | exact default | exact Classical.arbitrary _ | assumption))
  let mut enumWitness : Option (MVarId × Array Expr) := none
  for w in witnesses do
    if enumWitness.isNone && !(← w.isAssigned) then
      if let some values ← enumValues? (← w.getType) then enumWitness := some (w, values)
  match enumWitness with
  | none => closeHyps
  | some (w, values) =>
    let saved ← saveState
    let mut closed := false
    for value in values do
      unless closed do
        try
          w.assign value
          closeHyps
          closed := true
        catch _ =>
          saved.restore
    unless closed do
      throwError "apply_witness: no value of the enumeration closes the hypotheses"
  setGoals rest

/-- Normalize an imperative `SetM` program: associate the binds, and read a test that aborts as
`ensure`. -/
macro "setm_normalize" : tactic =>
  `(tactic| try simp only [bind_assoc, pure_bind, bind_pure, abort_bind, ite_else_abort,
      ite_then_abort])

/-- Prove a test of a `SetM` program. A value that is still open is fixed by the first condition
that determines it: an equation, a hypothesis, or an end of an interval. -/
syntax "setm_side" : tactic

/-- Prove `x ∈ SetM.run prog` for an imperative `SetM` program, following one run of it. `x` and
the values chosen on the way may be open. A sequence `p >>= f` is followed forwards, or else
backwards from `x`. A loop is followed when it can leave its state as it is: every iteration can,
or it repeats zero times. -/
syntax "setm_mem" : tactic

/-- Recursively decompose `(SetM.run prog).Nonempty` for imperative `SetM` programs. -/
syntax "setm_nonempty" : tactic

macro_rules
  | `(tactic| setm_side) =>
    `(tactic| first
      | (guard_setm_mem; setm_mem)
      | (fail_if_success guard_setm_mem
         try simp only [Set.mem_ofPred_eq]
         first
          | done
          | assumption
          | (with_reducible exact trivial)
          | (with_reducible rfl)
          | (with_reducible exact le_rfl)
          | ((with_reducible refine And.intro le_rfl ?_); setm_side)
          | ((with_reducible refine And.intro ?_ le_rfl); setm_side)
          | ((with_reducible refine And.intro ?_ ?_) <;> setm_side)
          | (guard_no_open_value; linarith)
          | ((with_reducible refine Or.inl ?_); setm_side)
          | ((with_reducible refine Or.inr ?_); setm_side)
          | (guard_no_open_value; grind)))

macro_rules
  | `(tactic| setm_mem) =>
    `(tactic| (
      unfold_setm_head
      setm_normalize
      first
        | ((apply_shape mem_pure_of); rfl)
        | (apply_shape mem_choose)
        | ((apply_shape mem_ensure_of); setm_side)
        | ((apply_shape mem_chooseFrom_of); setm_side)
        | (apply_shape mem_forIn_range_zero)
        | ((apply_shape mem_forIn_list_self); intro _ _; setm_mem)
        | ((apply_shape mem_forIn_range_self); intro _ _; setm_mem)
        | (apply_witness mem_run_bind_of with [setm_mem, setm_mem])
        | (apply_witness mem_run_bind_of_result with [setm_mem, setm_mem])
        | ((apply_shape mem_orElse_left); setm_mem)
        | ((apply_shape mem_orElse_right); setm_mem)
        | (split_ifs <;> setm_mem)
    ))

macro_rules
  | `(tactic| setm_nonempty) =>
    `(tactic| (
      unfold_setm_head
      setm_normalize
      first
        | (with_reducible exact nonempty_pure _)
        | (with_reducible exact nonempty_choose)
        | ((apply_shape nonempty_bind_orElse_left); setm_nonempty)
        | ((apply_shape nonempty_bind_orElse_right); setm_nonempty)
        | ((apply_shape nonempty_bind_choose_ensure_Icc_left)
           · linarith
           · setm_nonempty)
        | ((apply_shape nonempty_bind_choose_ensure_Icc_right)
           · linarith
           · setm_nonempty)
        | ((apply_shape nonempty_bind_choose); setm_nonempty)
        | (apply_witness nonempty_bind_choose_of with [setm_nonempty])
        | ((apply_shape nonempty_bind_ensure)
           · setm_side
           · setm_nonempty)
        | ((apply_shape nonempty_bind_Icc_left)
           · linarith
           · setm_nonempty)
        | ((apply_shape nonempty_bind_Icc_right)
           · linarith
           · setm_nonempty)
        | ((apply_shape nonempty_bind_norm_le)
           · linarith
           · setm_nonempty)
        | (apply_witness nonempty_bind_chooseFrom_of with [setm_side, setm_nonempty])
        | ((apply_shape nonempty_forIn_list)
           intro _ _ _
           setm_nonempty)
        | ((apply_shape nonempty_bind_forIn_list)
           · intro _ _ _; setm_nonempty
           · intro _; setm_nonempty)
        | ((apply_shape nonempty_forIn_range)
           intro _ _ _
           first | omega | setm_nonempty)
        | ((apply_shape nonempty_bind_forIn_range)
           · intro _ _ _; first | omega | setm_nonempty
           · intro _; setm_nonempty)
        | ((apply_shape nonempty_orElse_left); setm_nonempty)
        | ((apply_shape nonempty_orElse_right); setm_nonempty)
        | ((apply_shape nonempty_ensure); setm_side)
        | ((apply_shape nonempty_chooseFrom_Icc); linarith)
        | ((apply_shape nonempty_chooseFrom_norm_le); linarith)
        | ((apply_shape nonempty_chooseFrom_const_fun)
           try dsimp only
           first | exact ⟨rfl, rfl⟩ | rfl | simp_all)
        | (apply_witness nonempty_chooseFrom_of with [setm_side])
        | (split_ifs <;> setm_nonempty)
    ))

/-- Prove `bounds → ∀ st, domain st → (SetM.run (run st)).Nonempty` for imperative
`Controller` definitions. -/
macro "controller_total" : tactic =>
  `(tactic| (
    whnf_bounds_goal
    try simp only [and_imp]
    intros
    try dsimp only at *
    setm_nonempty
  ))

/-- Prove `∀ k s, k ∈ SetM.run (environment k s)`: the environment can leave the context as it
is. One run of the environment is followed that does so: the branch of a choice that keeps the
context, zero repetitions of a loop, a chosen value equal to the old one. -/
macro "environment_stays" : tactic =>
  `(tactic| (
    intros
    try dsimp only at *
    setm_mem
  ))

/-- Prove `bounds → ∀ k st, domain k st → ∃ k' ∈ SetM.run (update k st), domain k' st` for
standard pure discrete updates (such as the default `fun k _ => pure k`). -/
macro "update_total" : tactic =>
  `(tactic| (
    whnf_bounds_goal
    try simp only [and_imp]
    intros
    try dsimp only at *
    first
      | exact ⟨_, Set.mem_singleton _, by assumption⟩
      | exact ⟨_, Set.mem_singleton _, trivial⟩
      | (refine ⟨_, ?_, by assumption⟩; simp only [mem_run_pure])
      | (refine ⟨_, ?_, trivial⟩; simp only [mem_run_pure])
  ))

/-! ### Controller refinement tactic -/

open Lean Meta Elab Tactic in
/-- Unpack `SetM.run lhs ⊆ SetM.run rhs` (handling `HasSubset.Subset` and `Set.Subset`). -/
private def unpackSetMSubset (target : Expr) :
    Option ((Expr → Expr → Expr) × Expr × Expr × Expr × Expr) := do
  let target := target.consumeMData
  let (mkSub, lhsRun, rhsRun) ←
    if target.isAppOfArity ``HasSubset.Subset 4 || target.isAppOfArity ``LE.le 4 then
      some (fun l r => mkApp2 target.appFn!.appFn! l r, target.getArg! 2, target.getArg! 3)
    else if target.isAppOfArity ``Set.Subset 3 then
      some (fun l r => mkApp2 target.appFn!.appFn! l r, target.getArg! 1, target.getArg! 2)
    else
      none
  let lhsRun := lhsRun.consumeMData
  let rhsRun := rhsRun.consumeMData
  if lhsRun.isAppOfArity ``SetM.run 2 && rhsRun.isAppOfArity ``SetM.run 2 then
    some (mkSub, lhsRun, rhsRun, lhsRun.appArg!.consumeMData, rhsRun.appArg!.consumeMData)
  else
    none

open Lean Meta Elab Tactic in
/-- Unfold user-defined controller `def` heads on both sides of `SetM.run p ⊆ SetM.run q`. -/
elab "unfold_setm_subset_head" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if let some (mkSub, lhsRun, rhsRun, lhsProg, rhsProg) := unpackSetMSubset target then
    let lhs'? ← reduceSetMHead lhsProg
    let rhs'? ← reduceSetMHead rhsProg
    if lhs'?.isSome || rhs'?.isSome then
      let lhsNew := match lhs'? with | some p => mkApp lhsRun.appFn! p | none => lhsRun
      let rhsNew := match rhs'? with | some p => mkApp rhsRun.appFn! p | none => rhsRun
      let newGoal ← goal.replaceTargetDefEq (mkSub lhsNew rhsNew)
      replaceMainGoal [newGoal]

open Lean Meta Elab Tactic in
/-- Dispatch one structural step of `SetM.run p ⊆ SetM.run q` by inspecting the exact heads
of `p` and `q` (preventing spurious unification against `ensure` or `chooseFrom`). -/
elab "setm_subset_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, _, _, lhs, rhs) := unpackSetMSubset target
    | throwError "setm_subset_step: expected `SetM.run _ ⊆ SetM.run _`, got \
        {target.getAppFn} (arity {target.getAppNumArgs}): {target}"
  let lFn := lhs.getAppFn.consumeMData.constName?
  let rFn := rhs.getAppFn.consumeMData.constName?
  let isOrElse (n? : Option Name) : Bool :=
    n? == some ``OrElse.orElse || n? == some ``HOrElse.hOrElse
  if ← isDefEq lhs rhs then
    evalTactic (← `(tactic| exact Set.Subset.rfl))
  else if lFn == some ``CPSLib.abort then
    evalTactic (← `(tactic| exact CPSLib.ModelObligations.subset_abort))
  else if lFn == some ``Bind.bind && rFn == some ``Bind.bind then
    evalTactic (← `(tactic| apply CPSLib.ModelObligations.subset_bind))
  else if isOrElse lFn && isOrElse rFn then
    evalTactic (← `(tactic| apply CPSLib.ModelObligations.subset_orElse))
  else if lFn == some ``CPSLib.ensure && rFn == some ``CPSLib.ensure then
    evalTactic (← `(tactic| (
      apply CPSLib.ModelObligations.subset_ensure
      intro _
      try dsimp only at *
      first | assumption | linarith | grind)))
  else if lFn == some ``CPSLib.chooseFrom && rFn == some ``CPSLib.chooseFrom then
    evalTactic (← `(tactic| (
      apply CPSLib.ModelObligations.subset_chooseFrom
      intro _ _
      try dsimp only at *
      first | assumption | linarith | grind)))
  else if isOrElse rFn then
    evalTactic (← `(tactic| first
      | apply CPSLib.ModelObligations.subset_orElse_left
      | apply CPSLib.ModelObligations.subset_orElse_right))
  else if lFn == some ``ite || lFn == some ``dite || rFn == some ``ite || rFn == some ``dite then
    evalTactic (← `(tactic| split_ifs))
  else
    throwError "setm_subset_step: unsupported controller refinement shape:\n\
      lhs: {lhs}\nrhs: {rhs}"

open Lean Meta Elab Tactic in
/-- Introduce leading binders until the goal is a `⊆` (`HasSubset.Subset`, `LE.le`, or
`Set.Subset`). -/
elab "intro_until_subset" : tactic => do
  let mut goal ← getMainGoal
  while true do
    let target ← instantiateMVars (← goal.getType)
    let target := target.consumeMData
    if target.isAppOfArity ``HasSubset.Subset 4 || target.isAppOfArity ``LE.le 4 ||
        target.isAppOfArity ``Set.Subset 3 then
      break
    if target.isForall then
      let (_, goal') ← goal.intro1
      goal := goal'
    else
      break
  replaceMainGoal [goal]

/-- Recursively decompose `SetM.run p ⊆ SetM.run q` for imperative `SetM` controllers. -/
syntax "setm_subset" : tactic

macro_rules
  | `(tactic| setm_subset) =>
    `(tactic| (
      try exact Set.Subset.rfl
      try unfold_setm_subset_head
      try simp only [bind_assoc, pure_bind, bind_pure]
      try exact Set.Subset.rfl
      first
        | done
        | (setm_subset_step; all_goals (intro_until_subset; setm_subset))
    ))

/-- Prove `∀ st, domain st → inv st → SetM.run (c₁ st) ⊆ SetM.run (c₂ st)` for imperative
`SetM` controllers. -/
macro "controller_refines" : tactic =>
  `(tactic| (
    try simp only [and_imp]
    intro_until_subset
    setm_subset
  ))

end CPSLib.ModelObligations
