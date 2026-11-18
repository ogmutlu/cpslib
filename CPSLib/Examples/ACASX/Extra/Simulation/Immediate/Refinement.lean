import CPSLib.Examples.ACASX.Extra.Simulation.Immediate.Progs
import CPSLib.Examples.ACASX.ExplicitFormulations.Proof
import CPSLib.Core.Refinement

/-!
# Equivalence of the supplied-choice Model 1 programs

- `progQ_equiv_real` gives equality of the final result sets for the same rational
  inputs and supplied choices, under `BoundsQ`.
- `progR_equiv_original` recovers the original hybrid program by choosing the
  list of real choices nondeterministically.
- `progQ_refines_original` gives the resulting refinement from Q to the original
  hybrid program.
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
    immediateResponseProgQ p.rp p.hp p.rv p.alo state advisory choices =
      (loopQ p choices (state, advisory, [])).map (fun s => s.2.2.reverse) := by
  unfold immediateResponseProgQ
  change (loopQ p choices (state, advisory, [])).bind (fun s => some s.2.2.reverse) = _
  cases loopQ p choices (state, advisory, []) <;> rfl

theorem simulate_nil (p : Parameters) (state : State) (advisory : AdvisoryQ) :
    immediateResponseProgQ p.rp p.hp p.rv p.alo state advisory [] = some [] := by
  rw [simulate_eq_loop]
  rfl

/-- Recursive equation of the actual `do`/`for` program; no recursive interpreter is needed. -/
theorem simulate_cons (p : Parameters) (state : State) (advisory : AdvisoryQ)
    (choice : Choice) (choices : List Choice) :
    immediateResponseProgQ p.rp p.hp p.rv p.alo state advisory (choice :: choices) =
      if AdmissibleQ p state advisory choice then
        (immediateResponseProgQ p.rp p.hp p.rv p.alo (exactStep p.rv state choice.toCommand)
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
    (accepted : immediateResponseProgQ p.rp p.hp p.rv p.alo initial advisory choices = some trace) :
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

/-! ## Equivalence of the rational and real programs -/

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
theorem responseR_mem (p : Parameters) (choice : ChoiceR)
    (initial : Encounter) (advisory : Advisory) (after : Encounter × Advisory) :
    after ∈ SetM.run (responseR p choice initial advisory) ↔
      (choice.replacement.isSome = true →
        (choice.replacement.getD advisory).LoSafeFor
          initial p.rp p.hp p.rv p.alo) ∧
      (0 : ℝ) ≤ choice.duration ∧
      (∀ t ∈ Set.Icc (0 : ℝ) choice.duration,
        (choice.replacement.getD advisory).IsSatisfiedLo
          (initial.v + choice.acceleration * t) choice.acceleration p.alo) ∧
      after = (arrival initial p.rv choice.acceleration choice.duration,
        choice.replacement.getD advisory) := by
  cases h : choice.replacement <;> simp [responseR, h]

private theorem progR_eq_loop (p : Parameters) (choices : List ChoiceR)
    (initial : Encounter) (advisory : Advisory) :
    immediateResponseProgR p.rp p.hp p.rv p.alo initial advisory choices = (do
      let mut (state, active) := (initial, advisory)
      for choice in choices do
        (state, active) ← responseR p choice state active
      return ⟨state, active⟩) := by
  have height (h v a T : ℝ) :
      h - (a / 2 * T ^ 2 + v * T) = h - v * T - a * T ^ 2 / 2 := by
    ring
  simp only [immediateResponseProgR, responseR, arrival, flight, displacement, height]
  apply congrArg (fun loop : SetM (Encounter × Advisory) =>
    loop >>= fun (state, active) => pure (⟨state, active⟩ : Result))
  apply congrArg (fun step => forIn choices (initial, advisory) step)
  funext choice state
  split <;> simp only [bind_assoc, pure_bind]

@[simp] theorem progR_nil (p : Parameters) (initial : Encounter) (advisory : Advisory) :
    immediateResponseProgR p.rp p.hp p.rv p.alo initial advisory [] =
      pure ⟨initial, advisory⟩ := by
  simp [immediateResponseProgR]

theorem progR_cons (p : Parameters) (choice : ChoiceR) (choices : List ChoiceR)
    (initial : Encounter) (advisory : Advisory) :
    immediateResponseProgR p.rp p.hp p.rv p.alo initial advisory (choice :: choices) = (do
      let (after, next) ← responseR p choice initial advisory
      immediateResponseProgR p.rp p.hp p.rv p.alo after next choices) := by
  simp [progR_eq_loop]

@[simp] theorem advisoryAfter_cast (choice : Choice) (advisory : AdvisoryQ) :
    choice.toReal.replacement.getD advisory.toReal =
      (choice.advisoryAfter advisory).toReal := by
  cases h : choice.replacement <;> simp [Choice.toReal, Choice.advisoryAfter, h]

private theorem admissible_responseR (p : Parameters) (bounds : BoundsQ p)
    (state : State) (advisory : AdvisoryQ) (choice : Choice)
    (checks : AdmissibleQ p state advisory choice) :
    (arrival state.toReal p.rv choice.acceleration choice.duration,
      (choice.advisoryAfter advisory).toReal) ∈
      SetM.run (responseR p choice.toReal state.toReal advisory.toReal) := by
  rw [responseR_mem, advisoryAfter_cast]
  dsimp [Choice.toReal]
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro replacement
    have hrep : choice.replacement.isSome = true := by
      simpa using replacement
    exact (lexpl_iff_loSafeFor p state _ bounds).mp (checks.1 hrep)
  · exact_mod_cast checks.2.1
  · exact accepted_compliance _ _ _ _ (decide_eq_true checks.2)

private theorem simulate_real (p : Parameters) (bounds : BoundsQ p)
    (choices : List Choice) (initial : State) (advisory : AdvisoryQ) (trace : List Entry)
    (accepted : immediateResponseProgQ p.rp p.hp p.rv p.alo initial advisory choices = some trace) :
    (⟨(finish initial advisory trace).1.toReal,
      (finish initial advisory trace).2.toReal⟩ : Result) ∈
      SetM.run (immediateResponseProgR p.rp p.hp p.rv p.alo
        initial.toReal advisory.toReal (choices.map Choice.toReal)) := by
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
      rw [List.map_cons, progR_cons, mem_bind_iff]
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
        immediateResponseProgR p.rp p.hp p.rv p.alo s.toReal a.toReal (choices.map Choice.toReal))
      (fun _ => True) := by
  rintro ⟨initial, advisory⟩ _ result run
  change ∃ trace,
    immediateResponseProgQ p.rp p.hp p.rv p.alo initial advisory choices = some trace ∧
    result = ⟨(finish initial advisory trace).1.toReal,
      (finish initial advisory trace).2.toReal⟩ at run
  obtain ⟨trace, accepted, rfl⟩ := run
  exact simulate_real p bounds choices initial advisory trace accepted

private theorem responseR_admissible (p : Parameters) (bounds : BoundsQ p)
    (state : State) (advisory : AdvisoryQ) (choice : Choice)
    (after : Encounter × Advisory)
    (run : after ∈ SetM.run (responseR p choice.toReal state.toReal advisory.toReal)) :
    AdmissibleQ p state advisory choice ∧
      after = ((exactStep p.rv state choice.toCommand).toReal,
        (choice.advisoryAfter advisory).toReal) := by
  obtain ⟨guard, duration, compliance, rfl⟩ := (responseR_mem _ _ _ _ _).mp run
  rw [advisoryAfter_cast] at guard compliance ⊢
  dsimp [Choice.toReal] at guard duration compliance ⊢
  have hdur : 0 ≤ choice.duration := by exact_mod_cast duration
  refine ⟨⟨?_, hdur, ?_, ?_⟩, ?_⟩
  · intro replacement
    have hrep : (Option.map AdvisoryQ.toReal choice.replacement).isSome = true := by
      simpa using replacement
    exact (lexpl_iff_loSafeFor p state _ bounds).mpr (guard hrep)
  · have h0 := compliance 0 ⟨le_rfl, duration⟩
    simp only [mul_zero, add_zero] at h0
    exact (complies_cast _ _ _ _).mp h0
  · have hT := compliance choice.duration ⟨duration, le_rfl⟩
    exact (complies_cast _ _ _ _).mp (by push_cast; exact hT)
  · rw [exactStep_cast]

private theorem real_simulate (p : Parameters) (bounds : BoundsQ p)
    (choices : List Choice) (initial : State) (advisory : AdvisoryQ) (result : Result)
    (run : result ∈ SetM.run (immediateResponseProgR p.rp p.hp p.rv p.alo
      initial.toReal advisory.toReal (choices.map Choice.toReal))) :
    ∃ trace, immediateResponseProgQ p.rp p.hp p.rv p.alo initial advisory choices = some trace ∧
      result = ⟨(finish initial advisory trace).1.toReal,
        (finish initial advisory trace).2.toReal⟩ := by
  induction choices generalizing initial advisory with
  | nil =>
    rw [List.map_nil, progR_nil, mem_pure_iff] at run
    exact ⟨[], simulate_nil p initial advisory, run⟩
  | cons choice choices ih =>
    rw [List.map_cons, progR_cons, mem_bind_iff] at run
    obtain ⟨⟨after, next⟩, step, rest⟩ := run
    obtain ⟨checks, heq⟩ :=
      responseR_admissible p bounds initial advisory choice (after, next) step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨tail, tailAccepted, hres⟩ :=
      ih (exactStep p.rv initial choice.toCommand) (choice.advisoryAfter advisory) rest
    refine ⟨⟨choice, exactStep p.rv initial choice.toCommand⟩ :: tail, ?_, hres⟩
    simp only [simulate_cons, checks, ↓reduceIte, tailAccepted]
    rfl

/-- Under parameter bounds, R on rational inputs refines Q embedded into reals. -/
theorem real_refines_progQ (p : Parameters) (choices : List Choice) (bounds : BoundsQ p) :
    Refines
      (fun (s : State) (a : AdvisoryQ) =>
        immediateResponseProgR p.rp p.hp p.rv p.alo s.toReal a.toReal (choices.map Choice.toReal))
      (rationalExecution p choices) (fun _ => True) := by
  rintro ⟨initial, advisory⟩ _ result run
  exact real_simulate p bounds choices initial advisory result run

/-- Under parameter bounds, Q embedded into reals is equivalent to R on rational inputs. -/
theorem progQ_equiv_real (p : Parameters) (choices : List Choice) (bounds : BoundsQ p) :
    Equiv (rationalExecution p choices)
      (fun (s : State) (a : AdvisoryQ) =>
        immediateResponseProgR p.rp p.hp p.rv p.alo s.toReal a.toReal (choices.map Choice.toReal))
      (fun _ => True) := by
  intro st hpre
  exact Set.Subset.antisymm
    (progQ_refines_real p choices bounds st hpre)
    (real_refines_progQ p choices bounds st hpre)

/-! ## Equivalence with the original hybrid program -/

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
    (choice : ChoiceR)
    (guard : choice.replacement.elim True (fun next =>
      next.LoSafeFor state p.rp p.hp p.rv p.alo))
    (T : ℝ) (hT : 0 ≤ T) (path : ℝ → ℝ × ℝ × ℝ)
    (evolution : IsEvolution path
      (Evolvable.denotation (motionODE p.rv choice.acceleration))
      (domainLo p.alo choice.acceleration (choice.replacement.getD advisory))
      (state.r, state.h, state.v) T) :
    (⟨(path T).1, (path T).2.1, (path T).2.2⟩,
      choice.replacement.getD advisory) ∈
      SetM.run (hpStep p.rp p.hp p.rv p.alo (state, advisory)) := by
  cases hrep : choice.replacement with
  | none =>
    simp only [hrep, Option.getD_none] at evolution ⊢
    unfold hpStep
    apply bind_mem _ _ false _ (Set.mem_univ _)
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_mem _ _ choice.acceleration _ (Set.mem_univ _)
    apply bind_mem _ _ (path T) _
      (SemanticODE.mem_evolveSemantic _ _ _ T path hT evolution)
    exact Set.mem_singleton _
  | some next =>
    simp only [hrep, Option.getD_some] at evolution ⊢
    have safe : next.LoSafeFor state p.rp p.hp p.rv p.alo := by
      simpa only [hrep, Option.elim_some] using guard
    unfold hpStep
    apply bind_mem _ _ true _ (Set.mem_univ _)
    simp only [↓reduceIte]
    apply bind_mem _ _ next _ (Set.mem_univ _)
    apply bind_mem
      (ensure (next.LoSafeFor state p.rp p.hp p.rv p.alo)) _ () _ safe
    apply bind_mem _ _ choice.acceleration _ (Set.mem_univ _)
    apply bind_mem _ _ (path T) _
      (SemanticODE.mem_evolveSemantic _ _ _ T path hT evolution)
    exact Set.mem_singleton _

/-- A real supplied flight is one possible iteration of the original nondeterministic HP. -/
theorem responseR_iteration (p : Parameters) (choice : ChoiceR)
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
theorem progR_refines_original (p : Parameters) (choices : List ChoiceR) :
    Refines (fun (s : Encounter) (a : Advisory) =>
      immediateResponseProgR p.rp p.hp p.rv p.alo s a choices)
      (immediateResponseProg p.rp p.hp p.rv p.alo) (fun _ => True) := by
  rintro ⟨initial, advisory⟩ _ result run
  change result ∈ SetM.run
    (immediateResponseProgR p.rp p.hp p.rv p.alo initial advisory choices) at run
  change result ∈ SetM.run (immediateResponseProg p.rp p.hp p.rv p.alo initial advisory)
  apply SetM.of_wp_run_mem run
  rw [progR_eq_loop]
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

private theorem mem_evolve_iff [Evolvable α σ]
    (ode : α) (domain : σ → Prop) (st final : σ) :
    final ∈ SetM.run (evolve ode domain st) ↔
      ∃ duration : ℝ, 0 ≤ duration ∧ ∃ trajectory : ℝ → σ,
        IsEvolution trajectory (Evolvable.denotation ode) domain st duration ∧
        final = trajectory duration := by
  unfold evolve evolveSemantic
  change (final ∈ ⋃ duration ∈ {d : ℝ | 0 ≤ d},
    ⋃ trajectory ∈ {path : ℝ → σ |
      IsEvolution path (Evolvable.denotation ode) domain st duration},
      ({trajectory duration} : Set σ)) ↔ _
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_prop]

private theorem hpStep_eq (rp hp rv alo : ℝ) (state : Encounter × Advisory) :
    hpStep rp hp rv alo state = (do
      let replace ← choose Bool
      let advisory ←
        if replace then do
          let adv ← choose Advisory
          ensure (adv.LoSafeFor state.1 rp hp rv alo)
          pure adv
        else
          pure state.2
      let a ← choose ℝ
      let (r, h, v) ← evolve (motionODE rv a) (domainLo alo a advisory)
        (state.1.r, state.1.h, state.1.v)
      return (⟨r, h, v⟩, advisory)) := by
  unfold hpStep
  cases state
  simp only [pure_bind]

private theorem evolution_to_responseR (p : Parameters)
    (initial : Encounter) (advisory : Advisory) (replacement : Option Advisory)
    (guard : replacement.elim True (fun next => next.LoSafeFor initial p.rp p.hp p.rv p.alo))
    (a T : ℝ) (hT : 0 ≤ T) (path : ℝ → ℝ × ℝ × ℝ)
    (hevo : IsEvolution path (Evolvable.denotation (motionODE p.rv a))
      (domainLo p.alo a (replacement.getD advisory)) (initial.r, initial.h, initial.v) T) :
    (⟨(path T).1, (path T).2.1, (path T).2.2⟩, replacement.getD advisory) ∈
      SetM.run (responseR p ⟨a, T, replacement⟩ initial advisory) := by
  have hevo' : IsEvolution path (Evolvable.denotation (ACASX.Scalar.motion p.rv a))
      (domainLo p.alo a (replacement.getD advisory)) (initial.r, initial.h, initial.v) T := by
    simpa only [show motionODE (p.rv : ℝ) a = ACASX.Scalar.motion p.rv a from
      funext fun ⟨_, _, _⟩ => rfl] using hevo
  have hsol := ACASX.Scalar.motion_solution p.rv a initial.r initial.h initial.v T
    (domainLo p.alo a (replacement.getD advisory)) path hevo'
  refine (responseR_mem p ⟨a, T, replacement⟩ initial advisory _).mpr ⟨?_, hT, ?_, ?_⟩
  · cases hrep : replacement
    · simp
    · intro _; simpa only [hrep, Option.getD_some, Option.elim_some] using guard
  · intro t ht
    have hdom := hevo.2.1 t ht
    rw [hsol t ht] at hdom
    exact hdom
  · have hTsol := hsol T ⟨hT, le_rfl⟩
    simp [arrival, flight, displacement, hTsol]

theorem hpStep_exists_choiceR (p : Parameters)
    (initial : Encounter) (advisory : Advisory) (after : Encounter × Advisory)
    (step : after ∈ SetM.run (hpStep p.rp p.hp p.rv p.alo (initial, advisory))) :
    ∃ choice : ChoiceR,
      after ∈ SetM.run (responseR p choice initial advisory) := by
  rw [hpStep_eq, mem_bind_iff] at step
  obtain ⟨replace, _, step⟩ := step
  cases replace
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at step
    rw [mem_bind_iff] at step
    rcases step with ⟨a, _, step⟩
    rw [mem_bind_iff] at step
    rcases step with ⟨xt, hxt, heq⟩
    rw [mem_pure_iff] at heq
    rw [mem_evolve_iff] at hxt
    rcases hxt with ⟨T, hT, path, hevo, rfl⟩
    rw [heq]
    exact ⟨⟨a, T, none⟩,
      evolution_to_responseR p initial advisory none trivial a T hT path hevo⟩
  · simp only [↓reduceIte, pure_bind] at step
    rw [mem_bind_iff] at step
    rcases step with ⟨nextAdv, _, step⟩
    rw [mem_bind_iff] at step
    rcases step with ⟨_, hsafe, step⟩
    rw [mem_bind_iff] at step
    rcases step with ⟨a, _, step⟩
    rw [mem_bind_iff] at step
    rcases step with ⟨xt, hxt, heq⟩
    rw [mem_pure_iff] at heq
    rw [mem_evolve_iff] at hxt
    rcases hxt with ⟨T, hT, path, hevo, rfl⟩
    rw [heq]
    exact ⟨⟨a, T, some nextAdv⟩,
      evolution_to_responseR p initial advisory (some nextAdv) hsafe a T hT path hevo⟩

private theorem hpLoop_exists_choices (p : Parameters) (l : List ℕ)
    (initial : Encounter) (advisory : Advisory) (final : Encounter × Advisory)
    (loop : final ∈ SetM.run (forIn l (initial, advisory)
      (fun _ state => hpIteration p.rp p.hp p.rv p.alo state))) :
    ∃ choices : List ChoiceR,
      (⟨final.1, final.2⟩ : Result) ∈
        SetM.run (immediateResponseProgR p.rp p.hp p.rv p.alo initial advisory choices) := by
  induction l generalizing initial advisory with
  | nil =>
    rw [List.forIn_nil, mem_pure_iff] at loop
    subst loop
    exact ⟨[], by rw [progR_nil]; exact Set.mem_singleton _⟩
  | cons _ l ih =>
    rw [List.forIn_cons] at loop
    simp only [hpIteration, bind_assoc, pure_bind, mem_bind_iff] at loop
    obtain ⟨next, step, rest⟩ := loop
    obtain ⟨choice, hchoice⟩ := hpStep_exists_choiceR p initial advisory next step
    obtain ⟨choices, hchoices⟩ := ih next.1 next.2 rest
    refine ⟨choice :: choices, ?_⟩
    rw [progR_cons, mem_bind_iff]
    exact ⟨next, hchoice, hchoices⟩

/-- The original HP refines `immediateResponseProgR` with nondeterministically chosen `ChoiceR`s. -/
theorem original_refines_progR (p : Parameters) :
    Refines (immediateResponseProg p.rp p.hp p.rv p.alo)
      (fun (s : Encounter) (a : Advisory) => (do
        let choices ← choose (List ChoiceR)
        immediateResponseProgR p.rp p.hp p.rv p.alo s a choices : SetM Result))
      (fun _ => True) := by
  rintro ⟨initial, advisory⟩ _ result run
  change result ∈ SetM.run (immediateResponseProg p.rp p.hp p.rv p.alo initial advisory) at run
  change result ∈ SetM.run (choose (List ChoiceR) >>= fun choices =>
    immediateResponseProgR p.rp p.hp p.rv p.alo initial advisory choices)
  rw [original_eq_loop, mem_bind_iff] at run
  obtain ⟨n, _, run⟩ := run
  rw [mem_bind_iff] at run
  obtain ⟨final, hloop, heq⟩ := run
  rw [mem_pure_iff] at heq
  subst heq
  obtain ⟨choices, hchoices⟩ :=
    hpLoop_exists_choices p (List.range' 0 n) initial advisory final hloop
  exact bind_mem _ _ choices _ (Set.mem_univ _) hchoices

/-- `immediateResponseProgR` with nondeterministic real choices is equivalent to the original HP. -/
theorem progR_equiv_original (p : Parameters) :
    Equiv
      (fun (s : Encounter) (a : Advisory) => (do
        let choices ← choose (List ChoiceR)
        immediateResponseProgR p.rp p.hp p.rv p.alo s a choices : SetM Result))
      (immediateResponseProg p.rp p.hp p.rv p.alo)
      (fun _ => True) := by
  rintro ⟨initial, advisory⟩ hpre
  refine Set.Subset.antisymm ?_ (original_refines_progR p (initial, advisory) hpre)
  intro result run
  change result ∈ SetM.run (choose (List ChoiceR) >>= fun choices =>
    immediateResponseProgR p.rp p.hp p.rv p.alo initial advisory choices) at run
  rw [mem_bind_iff] at run
  obtain ⟨choices, _, run⟩ := run
  exact progR_refines_original p choices (initial, advisory) trivial run

/-! ## Refinement of the original hybrid program by Q -/

/-- Under parameter bounds, every successful Q result is an outcome of the original HP. -/
theorem progQ_refines_original (p : Parameters) (choices : List Choice) (bounds : BoundsQ p) :
    Refines (rationalExecution p choices)
      (fun (s : State) (a : AdvisoryQ) =>
        immediateResponseProg p.rp p.hp p.rv p.alo s.toReal a.toReal) (fun _ => True) := by
  apply Refines.trans (progQ_refines_real p choices bounds)
  rintro ⟨initial, advisory⟩ _ result run
  exact progR_refines_original p (choices.map Choice.toReal)
    (initial.toReal, advisory.toReal) trivial run

end ACASX.Extra.Immediate.Simulation
