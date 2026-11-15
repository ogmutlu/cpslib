import CPSLib.Examples.ACASX.Extra.Simulation.Progs
import CPSLib.Examples.ACASX.ExplicitFormulations.Proof
import CPSLib.Core.Refinement

/-!
# Supplied-choice program refinement

The main results are `progQ_refines_real`, `progR_refines_original`, and their
composition `progQ_refines_original`. The supplied choice list remains fixed.
The Q refinement theorems assume `BoundsQ p` explicitly; Q does not check these bounds at runtime.
Programs and the rational-to-real result embedding are in `Progs.lean`.
-/

open CPSLib

namespace ACASX.Extra.Immediate.Simulation

/-! ## Rational arithmetic and loop equations -/

/-- Proof and regression-check name for the endpoint checks in `immediateResponseProgQ`. -/
def checkSegment (advisory : AdvisoryQ) (alo : ℚ) (state : State) (cmd : Command) : Bool :=
  decide (0 ≤ cmd.duration ∧ Complies advisory alo state.v cmd.acceleration ∧
    Complies advisory alo (state.v + cmd.acceleration * cmd.duration) cmd.acceleration)

theorem cast_sign (direction : Direction) : (sign direction : ℝ) = direction.sign := by
  cases direction <;> norm_num [sign, Direction.sign]

theorem bounds_cast (p : Parameters) : Bounds p.rp p.hp p.rv p.alo ↔ BoundsQ p := by
  dsimp [Bounds, BoundsQ]
  norm_cast

/-- Rational evaluation is exactly the existing explicit real formula, including boundaries. -/
theorem lexpl_cast (p : Parameters) (state : State) (advisory : AdvisoryQ) :
    advisory.toReal.LoSafeForExplicit state.toReal p.rp p.hp p.rv p.alo ↔
      LexplQ p state advisory := by
  dsimp [Advisory.LoSafeForExplicit, Lexpl, maxI, State.toReal, AdvisoryQ.toReal, LexplQ]
  rw [← cast_sign]
  norm_cast

/-- The executable replacement guard agrees with the HP's unlimited-time implicit guard. -/
theorem lexpl_iff_loSafeFor (p : Parameters) (state : State) (advisory : AdvisoryQ)
    (bounds : BoundsQ p) :
    LexplQ p state advisory ↔
      advisory.toReal.LoSafeFor state.toReal p.rp p.hp p.rv p.alo := by
  exact (lexpl_cast p state advisory).symm.trans
    (immediate_regions_equivalent _ _ _ _ _ _ ((bounds_cast p).mpr bounds))

theorem exactStep_cast (rv : ℚ) (state : State) (cmd : Command) :
    (exactStep rv state cmd).toReal =
      arrival state.toReal rv cmd.acceleration cmd.duration := by
  dsimp [exactStep, State.toReal, arrival, flight, displacement]
  push_cast
  congr 1
  ring

theorem complies_cast (advisory : AdvisoryQ) (alo v a : ℚ) :
    advisory.toReal.IsSatisfiedLo v a alo ↔ Complies advisory alo v a := by
  simp only [Advisory.IsSatisfiedLo, AdvisoryQ.toReal, ← cast_sign]
  norm_cast

/-- Endpoint compliance suffices because velocity is affine and acceleration is constant. -/
theorem accepted_compliance (advisory : AdvisoryQ) (alo : ℚ) (state : State)
    (cmd : Command) (accepted : checkSegment advisory alo state cmd = true) :
    ∀ t ∈ Set.Icc (0 : ℝ) cmd.duration,
      advisory.toReal.IsSatisfiedLo ((state.v : ℝ) + cmd.acceleration * t)
        cmd.acceleration alo := by
  have checks := of_decide_eq_true accepted
  change 0 ≤ cmd.duration ∧ Complies advisory alo state.v cmd.acceleration ∧
    Complies advisory alo (state.v + cmd.acceleration * cmd.duration) cmd.acceleration
    at checks
  have start := (complies_cast advisory alo state.v cmd.acceleration).mpr checks.2.1
  have finish := (complies_cast advisory alo
    (state.v + cmd.acceleration * cmd.duration) cmd.acceleration).mpr checks.2.2
  push_cast at finish
  intro t ht
  rcases start with hs | ha
  · rcases finish with hf | ha
    · dsimp [Advisory.IsSatisfiedLo] at hs hf ⊢
      by_cases slope : 0 ≤ advisory.toReal.direction.sign * (cmd.acceleration : ℝ)
      · left
        nlinarith [mul_nonneg slope ht.1]
      · left
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge slope) (sub_nonneg.mpr ht.2)]
    · exact Or.inr ha
  · exact Or.inr ha

private def loopQ (p : Parameters) (choices : List Choice)
    (s : State × AdvisoryQ × List Entry) : Option (State × AdvisoryQ × List Entry) :=
  forIn choices s fun choice (state, advisory, trace) => do
    let next := choice.advisoryAfter advisory
    if choice.replacement.isSome then
      unless LexplQ p state next do none
    unless 0 ≤ choice.duration ∧ Complies next p.alo state.v choice.acceleration ∧
        Complies next p.alo (state.v + choice.acceleration * choice.duration)
          choice.acceleration do none
    let after := exactStep p.rv state choice.toCommand
    return .yield (after, next, ⟨choice, after⟩ :: trace)

/-- Computational conditions for one supplied choice; used only in the proof library. -/
def AdmissibleQ (p : Parameters) (state : State) (advisory : AdvisoryQ) (choice : Choice) :
    Prop :=
  (choice.replacement.isSome = true → LexplQ p state (choice.advisoryAfter advisory)) ∧
    0 ≤ choice.duration ∧
    Complies (choice.advisoryAfter advisory) p.alo state.v choice.acceleration ∧
    Complies (choice.advisoryAfter advisory) p.alo
      (state.v + choice.acceleration * choice.duration) choice.acceleration

instance (p : Parameters) (state : State) (advisory : AdvisoryQ) (choice : Choice) :
    Decidable (AdmissibleQ p state advisory choice) := inferInstanceAs (Decidable (_ ∧ _))

private theorem loopQ_history (p : Parameters) (choices : List Choice) (state : State)
    (advisory : AdvisoryQ) (prior : List Entry) :
    loopQ p choices (state, advisory, prior) =
      (loopQ p choices (state, advisory, [])).map
        (fun s => (s.1, s.2.1, s.2.2 ++ prior)) := by
  induction choices generalizing state advisory prior with
  | nil => rfl
  | cons choice choices ih =>
    simp only [loopQ, List.forIn_cons]
    by_cases replace : choice.replacement.isSome = true <;>
      by_cases safe : LexplQ p state (choice.advisoryAfter advisory) <;>
      by_cases compliant : 0 ≤ choice.duration ∧
        Complies (choice.advisoryAfter advisory) p.alo state.v choice.acceleration ∧
        Complies (choice.advisoryAfter advisory) p.alo
          (state.v + choice.acceleration * choice.duration) choice.acceleration <;>
      simp only [replace, safe, compliant, ite_true, ite_false, Option.pure_def,
        Option.bind_eq_bind, Option.bind_none, Option.map_bind,
        Function.comp_apply, Option.map_none, Bool.false_eq_true, ite_self]
    all_goals
      change loopQ p choices (exactStep p.rv state choice.toCommand,
        choice.advisoryAfter advisory, ⟨choice, exactStep p.rv state choice.toCommand⟩ :: prior) =
        (loopQ p choices (exactStep p.rv state choice.toCommand,
          choice.advisoryAfter advisory, [⟨choice, exactStep p.rv state choice.toCommand⟩])).map
          (fun s => (s.1, s.2.1, s.2.2 ++ prior))
      rw [ih _ _ (⟨choice, exactStep p.rv state choice.toCommand⟩ :: prior),
        ih _ _ ([⟨choice, exactStep p.rv state choice.toCommand⟩])]
      cases loopQ p choices (exactStep p.rv state choice.toCommand,
        choice.advisoryAfter advisory, []) <;> simp [List.append_assoc]

private theorem simulate_eq_loop (p : Parameters) (state : State) (advisory : AdvisoryQ)
    (choices : List Choice) :
    immediateResponseProgQ p state advisory choices =
      (loopQ p choices (state, advisory, [])).map (fun s => s.2.2.reverse) := by
  unfold immediateResponseProgQ
  change (loopQ p choices (state, advisory, [])).bind (fun s => some s.2.2.reverse) = _
  cases loopQ p choices (state, advisory, []) <;> rfl

theorem simulate_nil (p : Parameters) (state : State) (advisory : AdvisoryQ) :
    immediateResponseProgQ p state advisory [] = some [] := by
  rw [simulate_eq_loop]
  rfl

/-- Recursive equation of the actual `do`/`for` program; no recursive interpreter is needed. -/
theorem simulate_cons (p : Parameters) (state : State) (advisory : AdvisoryQ)
    (choice : Choice) (choices : List Choice) :
    immediateResponseProgQ p state advisory (choice :: choices) =
      if AdmissibleQ p state advisory choice then
        (immediateResponseProgQ p (exactStep p.rv state choice.toCommand)
          (choice.advisoryAfter advisory) choices).map
          (fun trace => ⟨choice, exactStep p.rv state choice.toCommand⟩ :: trace)
      else none := by
  simp only [simulate_eq_loop, loopQ, List.forIn_cons]
  by_cases replace : choice.replacement.isSome = true <;>
    by_cases safe : LexplQ p state (choice.advisoryAfter advisory) <;>
    by_cases compliant : 0 ≤ choice.duration ∧
      Complies (choice.advisoryAfter advisory) p.alo state.v choice.acceleration ∧
      Complies (choice.advisoryAfter advisory) p.alo
        (state.v + choice.acceleration * choice.duration) choice.acceleration <;>
    simp only [AdmissibleQ, replace, safe, compliant, ite_true, ite_false,
      true_implies, false_implies, true_and, false_and, and_false,
      Option.pure_def, Option.bind_eq_bind, Option.bind_none, Option.bind_some,
      Option.map_map, Option.map_none, Bool.false_eq_true, ite_self]
  all_goals
    change (loopQ p choices (exactStep p.rv state choice.toCommand,
      choice.advisoryAfter advisory, [⟨choice, exactStep p.rv state choice.toCommand⟩])).map
        (fun s => s.2.2.reverse) =
      (loopQ p choices (exactStep p.rv state choice.toCommand,
        choice.advisoryAfter advisory, [])).map
        (fun s => ⟨choice, exactStep p.rv state choice.toCommand⟩ :: s.2.2.reverse)
    rw [loopQ_history]
    cases loopQ p choices (exactStep p.rv state choice.toCommand,
      choice.advisoryAfter advisory, []) <;> simp

theorem simulate_choices (p : Parameters) (initial : State) (advisory : AdvisoryQ)
    (choices : List Choice) (trace : List Entry)
    (accepted : immediateResponseProgQ p initial advisory choices = some trace) :
    trace.map Entry.choice = choices := by
  induction choices generalizing initial advisory trace with
  | nil =>
    rw [simulate_nil] at accepted
    cases Option.some.inj accepted
    rfl
  | cons choice choices ih =>
    rw [simulate_cons] at accepted
    split at accepted
    · obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp accepted
      exact congrArg (List.cons choice) (ih _ _ _ ht)
    · contradiction

/-! ## The real program refines the original HP -/

theorem bind_mem {α β : Type} (p : SetM α) (f : α → SetM β)
    (x : α) (y : β) (hx : x ∈ SetM.run p) (hy : y ∈ SetM.run (f x)) :
    y ∈ SetM.run (p >>= f) :=
  Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hy⟩⟩

/-- One original nondeterministic iteration, before the `for` loop's yield marker. -/
private def hpStep (rp hp rv alo : ℝ) (state : Encounter × Advisory) :
    SetM (Encounter × Advisory) := do
  let mut (encounter, advisory) := state
  let replace ← choose Bool
  if replace then
    advisory ← choose Advisory
    ensure (advisory.LoSafeFor encounter rp hp rv alo)
  let a ← choose ℝ
  let (r, h, v) ← evolve (motionODE rv a) (domainLo alo a advisory)
    (encounter.r, encounter.h, encounter.v)
  return (⟨r, h, v⟩, advisory)

/-- The original loop body with its yield marker. -/
private def hpIteration (rp hp rv alo : ℝ) (state : Encounter × Advisory) :
    SetM (ForInStep (Encounter × Advisory)) := do
  let next ← hpStep rp hp rv alo state
  return .yield next

theorem original_eq_loop (rp hp rv alo : ℝ) (initial : Encounter) (advisory : Advisory) :
    immediateResponseProg rp hp rv alo initial advisory = (do
      let n ← choose ℕ
      let state ← forIn (List.range' 0 n) (initial, advisory)
        (fun _ state => hpIteration rp hp rv alo state)
      pure (⟨state.1, state.2⟩ : Result)) := by
  simp only [immediateResponseProg, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  simp only [hpIteration, hpStep, bind_pure_comp, map_bind,
    apply_ite, Functor.map_map]

theorem iteration_path (p : Parameters) (state : Encounter) (advisory : Advisory)
    (choice : Choice)
    (guard : choice.replacement.elim True (fun next =>
      next.toReal.LoSafeFor state p.rp p.hp p.rv p.alo))
    (T : ℝ) (hT : 0 ≤ T) (path : ℝ → ℝ × ℝ × ℝ)
    (evolution : IsEvolution path
      (Evolvable.denotation (motionODE p.rv choice.acceleration))
      (domainLo p.alo choice.acceleration ((choice.replacement.map AdvisoryQ.toReal).getD advisory))
      (state.r, state.h, state.v) T) :
    (⟨(path T).1, (path T).2.1, (path T).2.2⟩,
      (choice.replacement.map AdvisoryQ.toReal).getD advisory) ∈
      SetM.run (hpStep p.rp p.hp p.rv p.alo (state, advisory)) := by
  cases hrep : choice.replacement with
  | none =>
    simp only [hrep, Option.map_none, Option.getD_none] at evolution ⊢
    unfold hpStep
    apply bind_mem _ _ false _ (Set.mem_univ _)
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_mem _ _ (choice.acceleration : ℝ) _ (Set.mem_univ _)
    apply bind_mem _ _ (path T) _
      (SemanticODE.mem_evolveSemantic _ _ _ T path hT evolution)
    exact Set.mem_singleton _
  | some next =>
    simp only [hrep, Option.map_some, Option.getD_some] at evolution ⊢
    have safe : next.toReal.LoSafeFor state p.rp p.hp p.rv p.alo := by
      simpa only [hrep, Option.elim_some] using guard
    unfold hpStep
    apply bind_mem _ _ true _ (Set.mem_univ _)
    simp only [↓reduceIte]
    apply bind_mem _ _ next.toReal _ (Set.mem_univ _)
    apply bind_mem
      (ensure (next.toReal.LoSafeFor state p.rp p.hp p.rv p.alo)) _ () _ safe
    apply bind_mem _ _ (choice.acceleration : ℝ) _ (Set.mem_univ _)
    apply bind_mem _ _ (path T) _
      (SemanticODE.mem_evolveSemantic _ _ _ T path hT evolution)
    exact Set.mem_singleton _


@[simp] theorem mem_bind_iff {α β : Type} (xs : SetM α) (f : α → SetM β) (y : β) :
    y ∈ SetM.run (xs >>= f) ↔ ∃ x ∈ SetM.run xs, y ∈ SetM.run (f x) := by
  change y ∈ ⋃ x ∈ SetM.run xs, SetM.run (f x) ↔ _
  simp only [Set.mem_iUnion, exists_prop]

@[simp] theorem mem_pure_iff {α : Type} (x y : α) :
    y ∈ SetM.run (pure x : SetM α) ↔ y = x := Set.mem_singleton_iff

@[simp] theorem mem_ensure_iff (P : Prop) (u : Unit) :
    u ∈ SetM.run (ensure P) ↔ P := Iff.rfl

@[simp] theorem mem_map_iff {α β : Type} (xs : SetM α) (f : α → β) (y : β) :
    y ∈ SetM.run (f <$> xs) ↔ ∃ x ∈ SetM.run xs, y = f x := by
  rw [map_eq_pure_bind, mem_bind_iff]
  simp only [mem_pure_iff]

@[simp] theorem mem_abort_iff {α : Type} (y : α) :
    y ∈ SetM.run (abort : SetM α) ↔ False := Iff.rfl

/-- The real flight checks precisely the original guard and the entire continuous domain. -/
theorem responseR_mem (p : Parameters) (choice : Choice)
    (initial : Encounter) (advisory : Advisory) (after : Encounter × Advisory) :
    after ∈ SetM.run (responseR p choice initial advisory) ↔
      (choice.replacement.isSome = true →
        ((choice.replacement.map AdvisoryQ.toReal).getD advisory).LoSafeFor
          initial p.rp p.hp p.rv p.alo) ∧
      (0 : ℝ) ≤ choice.duration ∧
      (∀ t ∈ Set.Icc (0 : ℝ) choice.duration,
        ((choice.replacement.map AdvisoryQ.toReal).getD advisory).IsSatisfiedLo
          (initial.v + choice.acceleration * t) choice.acceleration p.alo) ∧
      after = (arrival initial p.rv choice.acceleration choice.duration,
        (choice.replacement.map AdvisoryQ.toReal).getD advisory) := by
  cases h : choice.replacement <;> simp [responseR, h]

/-- A real supplied flight is one possible iteration of the original nondeterministic HP. -/
theorem responseR_iteration (p : Parameters) (choice : Choice)
    (initial : Encounter) (advisory : Advisory) (after : Encounter × Advisory)
    (run : after ∈ SetM.run (responseR p choice initial advisory)) :
    ForInStep.yield after ∈ SetM.run (hpIteration p.rp p.hp p.rv p.alo (initial, advisory)) := by
  obtain ⟨guard, duration, compliance, rfl⟩ := (responseR_mem _ _ _ _ _).mp run
  simp only [hpIteration, mem_bind_iff, mem_pure_iff]
  refine ⟨_, ?_, rfl⟩
  apply iteration_path p initial advisory choice ?_ choice.duration duration
    (flight initial p.rv choice.acceleration)
    (flight_evolution _ _ _ _ _ _ compliance)
  cases h : choice.replacement
  · simp
  · simpa [h] using guard

@[simp] theorem progR_nil (p : Parameters) (initial : Encounter) (advisory : Advisory) :
    immediateResponseProgR p [] initial advisory = pure ⟨initial, advisory⟩ := by
  simp [immediateResponseProgR]

theorem progR_cons (p : Parameters) (choice : Choice) (choices : List Choice)
    (initial : Encounter) (advisory : Advisory) :
    immediateResponseProgR p (choice :: choices) initial advisory = (do
      let (after, next) ← responseR p choice initial advisory
      immediateResponseProgR p choices after next) := by
  simp [immediateResponseProgR]

private theorem original_step (p : Parameters) (initial : Encounter) (advisory : Advisory)
    (current next : Encounter × Advisory)
    (reachable : (⟨current.1, current.2⟩ : Result) ∈
      SetM.run (immediateResponseProg p.rp p.hp p.rv p.alo initial advisory))
    (step : ForInStep.yield next ∈ SetM.run
      (hpIteration p.rp p.hp p.rv p.alo current)) :
    (⟨next.1, next.2⟩ : Result) ∈
      SetM.run (immediateResponseProg p.rp p.hp p.rv p.alo initial advisory) := by
  simp only [original_eq_loop] at reachable ⊢
  rw [mem_bind_iff] at reachable
  obtain ⟨n, _, reachable⟩ := reachable
  rw [mem_bind_iff] at reachable
  obtain ⟨pair, loop, eq⟩ := reachable
  have pair_eq : pair = current := by
    have eq := mem_pure_iff _ _ |>.mp eq
    cases pair; cases current; cases eq; rfl
  subst pair
  refine bind_mem _ _ (n + 1) _ (Set.mem_univ _) ?_
  refine bind_mem _ _ next _ ?_ (Set.mem_singleton _)
  have range_eq (m : ℕ) :
      ForIn.forIn [:m] (initial, advisory)
        (fun _ s => do
          let next ← hpStep p.rp p.hp p.rv p.alo s
          return ForInStep.yield next) =
      forIn (List.range' 0 m) (initial, advisory)
        (fun _ s => hpIteration p.rp p.hp p.rv p.alo s) := by
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, hpIteration]
  rw [← range_eq, TimeRefinesEvent.forIn_range_succ]
  refine bind_mem _ _ current _ ?_ ?_
  · simpa only [range_eq] using loop
  · simp only [hpIteration, mem_bind_iff, mem_pure_iff, ForInStep.yield.injEq] at step
    obtain ⟨candidate, candidateRun, eq⟩ := step
    cases eq
    exact candidateRun

open Std.WP
set_option experimental.vcgen true

/-- Every supplied-choice real execution is an execution of the original HP. -/
theorem progR_refines_original (p : Parameters) (choices : List Choice) :
    Refines (immediateResponseProgR p choices)
      (immediateResponseProg p.rp p.hp p.rv p.alo) (fun _ => True) := by
  rintro ⟨initial, advisory⟩ _ result run
  change result ∈ SetM.run (immediateResponseProgR p choices initial advisory) at run
  change result ∈ SetM.run (immediateResponseProg p.rp p.hp p.rv p.alo initial advisory)
  apply SetM.of_wp_run_mem run
  unfold immediateResponseProgR
  (vcgen (errorOnMissingSpec := false) invariants
    | inv1 => fun _pref _suff (s, a) =>
      (⟨s, a⟩ : Result) ∈ SetM.run
        (immediateResponseProg p.rp p.hp p.rv p.alo initial advisory))
  · exact zero_iterations _ _ _ _ _ _
  · assumption
  · rename_i pref choice suff eq current active reachable
    intro ⟨after, next⟩ step
    simp only [binderNameHint, SetM.wp_pure]
    exact original_step p initial advisory (current, active) (after, next) reachable
      (responseR_iteration p choice current active (after, next) step)

/-! ## The executable Q program refines the matching real program -/

@[simp] theorem advisoryAfter_cast (choice : Choice) (advisory : AdvisoryQ) :
    (choice.replacement.map AdvisoryQ.toReal).getD advisory.toReal =
      (choice.advisoryAfter advisory).toReal := by
  cases h : choice.replacement <;> simp [Choice.advisoryAfter, h]

private theorem admissible_responseR (p : Parameters) (bounds : BoundsQ p)
    (state : State) (advisory : AdvisoryQ) (choice : Choice)
    (checks : AdmissibleQ p state advisory choice) :
    (arrival state.toReal p.rv choice.acceleration choice.duration,
      (choice.advisoryAfter advisory).toReal) ∈
      SetM.run (responseR p choice state.toReal advisory.toReal) := by
  rw [responseR_mem, advisoryAfter_cast]
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro replacement
    exact (lexpl_iff_loSafeFor p state _ bounds).mp (checks.1 replacement)
  · exact_mod_cast checks.2.1
  · exact accepted_compliance _ _ _ _ (decide_eq_true checks.2)

private theorem simulate_real (p : Parameters) (bounds : BoundsQ p)
    (choices : List Choice) (initial : State) (advisory : AdvisoryQ) (trace : List Entry)
    (accepted : immediateResponseProgQ p initial advisory choices = some trace) :
    (⟨(finish initial advisory trace).1.toReal,
      (finish initial advisory trace).2.toReal⟩ : Result) ∈
      SetM.run (immediateResponseProgR p choices initial.toReal advisory.toReal) := by
  induction choices generalizing initial advisory trace with
  | nil =>
    rw [simulate_nil] at accepted
    cases Option.some.inj accepted
    simp [finish]
  | cons choice choices ih =>
    rw [simulate_cons] at accepted
    split at accepted
    next checks =>
      obtain ⟨tail, tailAccepted, rfl⟩ := Option.map_eq_some_iff.mp accepted
      rw [progR_cons, mem_bind_iff]
      refine ⟨((exactStep p.rv initial choice.toCommand).toReal,
        (choice.advisoryAfter advisory).toReal), ?_, ?_⟩
      · rw [exactStep_cast]
        exact admissible_responseR p bounds initial advisory choice checks
      · exact ih _ _ tail tailAccepted
    next rejected => contradiction

/-- Under parameter bounds, Q embedded into reals refines R with the same choice list. -/
theorem progQ_refines_real (p : Parameters) (choices : List Choice) (bounds : BoundsQ p) :
    Refines (rationalExecution p choices)
      (fun (s : State) (a : AdvisoryQ) =>
        immediateResponseProgR p choices s.toReal a.toReal) (fun _ => True) := by
  rintro ⟨initial, advisory⟩ _ result run
  change ∃ trace, immediateResponseProgQ p initial advisory choices = some trace ∧
    result = ⟨(finish initial advisory trace).1.toReal,
      (finish initial advisory trace).2.toReal⟩ at run
  obtain ⟨trace, accepted, rfl⟩ := run
  exact simulate_real p bounds choices initial advisory trace accepted

/-- Under parameter bounds, every successful Q result is an outcome of the original HP. -/
theorem progQ_refines_original (p : Parameters) (choices : List Choice) (bounds : BoundsQ p) :
    Refines (rationalExecution p choices)
      (fun (s : State) (a : AdvisoryQ) =>
        immediateResponseProg p.rp p.hp p.rv p.alo s.toReal a.toReal) (fun _ => True) := by
  apply Refines.trans (progQ_refines_real p choices bounds)
  rintro ⟨initial, advisory⟩ _ result run
  exact progR_refines_original p choices (initial.toReal, advisory.toReal) trivial run

end ACASX.Extra.Immediate.Simulation
