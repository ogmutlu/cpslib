import CPSLib.Examples.ACASX.Model
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Models 1 and 5: executions that make progress

These are existential execution results for the original immediate and safeable programs.
They do not impose fairness: the program also permits zero iterations and duration zero.
The polynomial path is certified over the entire real interval, independently of sampling.
-/

open CPSLib

namespace ACASX.Extra.Immediate

/-- Constant-acceleration solution of `motionODE`, in the model's coordinate order. -/
noncomputable def flight (initial : Encounter) (rv a t : ℝ) : ℝ × ℝ × ℝ :=
  (initial.r - rv * t, initial.h - displacement a initial.v t, initial.v + a * t)

noncomputable def arrival (initial : Encounter) (rv a t : ℝ) : Encounter :=
  ⟨(flight initial rv a t).1, (flight initial rv a t).2.1,
    (flight initial rv a t).2.2⟩

theorem flight_derivative (initial : Encounter) (rv a t : ℝ) :
    HasDerivAt (flight initial rv a) (motionODE rv a (flight initial rv a t)) t := by
  change HasDerivAt (fun s => (initial.r - rv * s,
    initial.h - (a / 2 * s ^ 2 + initial.v * s), initial.v + a * s))
    (-rv, -(initial.v + a * t), a) t
  convert! (((hasDerivAt_const t initial.r).sub ((hasDerivAt_id t).const_mul rv)).prodMk
    (((hasDerivAt_const t initial.h).sub
      ((((hasDerivAt_id t).pow 2).const_mul (a / 2)).add
        ((hasDerivAt_id t).const_mul initial.v))).prodMk
      ((hasDerivAt_const t initial.v).add ((hasDerivAt_id t).const_mul a)))) using 1
  ext <;> simp
  ring

/-- Any interval on which compliance holds gives a genuine semantic evolution. -/
theorem flight_evolution (initial : Encounter) (advisory : Advisory) (rv alo a T : ℝ)
    (compliance : ∀ t ∈ Set.Icc 0 T,
      advisory.IsSatisfiedLo (initial.v + a * t) a alo) :
    IsEvolution (flight initial rv a) (Evolvable.denotation (motionODE rv a))
      (domainLo alo a advisory) (initial.r, initial.h, initial.v) T := by
  exact ⟨by simp [flight, displacement], compliance,
    fun t _ => (flight_derivative initial rv a t).hasDerivWithinAt⟩

private theorem bind_mem {α β : Type} (p : SetM α) (f : α → SetM β)
    (x : α) (y : β) (hx : x ∈ SetM.run p) (hy : y ∈ SetM.run (f x)) :
    y ∈ SetM.run (p >>= f) :=
  Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hy⟩⟩

/-- The zero-iteration result exists for every input, including unsafe inputs. -/
theorem zero_iterations (rp hp rv alo : ℝ) (initial : Encounter) (advisory : Advisory) :
    (⟨initial, advisory⟩ : Result) ∈
      SetM.run (immediateResponseProg rp hp rv alo initial advisory) := by
  unfold immediateResponseProg
  apply bind_mem _ _ 0 _ (Set.mem_univ _)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  norm_num only [List.range', List.forIn_nil, pure_bind]
  exact Set.mem_singleton _

/-- Keep the advisory and perform one compliant flight segment of the chosen duration. -/
theorem one_iteration (rp hp rv alo a T : ℝ) (initial : Encounter) (advisory : Advisory)
    (hT : 0 ≤ T)
    (compliance : ∀ t ∈ Set.Icc 0 T,
      advisory.IsSatisfiedLo (initial.v + a * t) a alo) :
    (⟨arrival initial rv a T, advisory⟩ : Result) ∈
      SetM.run (immediateResponseProg rp hp rv alo initial advisory) := by
  unfold immediateResponseProg
  apply bind_mem _ _ 1 _ (Set.mem_univ _)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  norm_num only [List.range', List.forIn_cons, List.forIn_nil]
  simp only [bind_assoc]
  apply bind_mem _ _ false _ (Set.mem_univ _)
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [bind_assoc]
  apply bind_mem _ _ a _ (Set.mem_univ _)
  apply bind_mem _ _ (flight initial rv a T) _
    (SemanticODE.mem_evolveSemantic _ _ _ T _ hT
      (flight_evolution initial advisory rv alo a T compliance))
  simp only [pure_bind]
  exact Set.mem_singleton _

/-- Acceleration in the advisory direction always satisfies the lower response condition. -/
theorem directed_acceleration_complies (advisory : Advisory) (v alo : ℝ) :
    advisory.IsSatisfiedLo v (advisory.direction.sign * alo) alo := by
  cases advisory with
  | mk direction targetv => cases direction <;> simp [Advisory.IsSatisfiedLo, Direction.sign]

/-- Every positive duration admits a compliant one-segment execution. -/
theorem positive_duration_run (rp hp rv alo T : ℝ) (initial : Encounter)
    (advisory : Advisory) (hT : 0 < T) :
    IsEvolution (flight initial rv (advisory.direction.sign * alo))
      (Evolvable.denotation (motionODE rv (advisory.direction.sign * alo)))
      (domainLo alo (advisory.direction.sign * alo) advisory)
      (initial.r, initial.h, initial.v) T ∧
    (⟨arrival initial rv (advisory.direction.sign * alo) T, advisory⟩ : Result) ∈
      SetM.run (immediateResponseProg rp hp rv alo initial advisory) := by
  exact ⟨flight_evolution _ _ _ _ _ _ (fun _ _ => directed_acceleration_complies _ _ _),
    one_iteration _ _ _ _ _ _ _ _ hT.le
      (fun _ _ => directed_acceleration_complies _ _ _)⟩

/-- The hypotheses of `ACASX.immediate_safe`, with `Bounds` expanded, admit an execution
that changes vertical velocity. Keep the current advisory and accelerate in its direction
for one time unit. The initial safe-region hypothesis is only needed for safety. -/
theorem exists_run_under_safety_assumptions
    (rp hp rv alo : ℝ) (initial : Encounter) (advisory : Advisory)
    (bounds : 0 ≤ rp ∧ 0 < hp ∧ 0 ≤ rv ∧ 0 < alo)
    (_safe : advisory.LoSafeFor initial rp hp rv alo) :
    ∃ result ∈ SetM.run (immediateResponseProg rp hp rv alo initial advisory),
      result.encounter.v ≠ initial.v := by
  let a := advisory.direction.sign * alo
  let result : Result := ⟨arrival initial rv a 1, advisory⟩
  have run : result ∈ SetM.run (immediateResponseProg rp hp rv alo initial advisory) :=
    (positive_duration_run rp hp rv alo 1 initial advisory zero_lt_one).2
  refine ⟨result, run, ?_⟩
  cases direction : advisory.direction <;>
    simp [result, arrival, flight, a, direction, Direction.sign, bounds.2.2.2.ne']

/-- With positive horizontal speed, a positive-duration witness changes the state. -/
theorem positive_duration_changes_range (initial : Encounter) (rv a T : ℝ)
    (hrv : 0 < rv) (hT : 0 < T) : (arrival initial rv a T).r < initial.r := by
  dsimp [arrival, flight]
  nlinarith [mul_pos hrv hT]

/-- If the target has not been met, directed acceleration reaches it in finite time. -/
theorem reaches_target (rp hp rv alo : ℝ) (initial : Encounter) (advisory : Advisory)
    (ha : 0 < alo)
    (below_target : advisory.direction.sign * initial.v <
      advisory.direction.sign * advisory.targetv) :
    ∃ T : ℝ, 0 < T ∧
      (⟨arrival initial rv (advisory.direction.sign * alo) T, advisory⟩ : Result) ∈
        SetM.run (immediateResponseProg rp hp rv alo initial advisory) ∧
      (arrival initial rv (advisory.direction.sign * alo) T).v = advisory.targetv := by
  have gap : 0 < advisory.direction.sign * (advisory.targetv - initial.v) := by
    nlinarith
  have shortfall : advisory.shortfallOf initial.v =
      advisory.direction.sign * (advisory.targetv - initial.v) := max_eq_right gap.le
  have hT : 0 < advisory.shortfallOf initial.v / alo := by
    rw [shortfall]
    exact div_pos gap ha
  refine ⟨advisory.shortfallOf initial.v / alo, hT,
    (positive_duration_run _ _ _ _ _ _ _ hT).2, ?_⟩
  dsimp [arrival, flight]
  rw [shortfall]
  rcases advisory with ⟨direction, targetv⟩
  cases direction <;> simp only [Direction.sign] <;> field_simp <;> ring

end ACASX.Extra.Immediate

namespace ACASX.Extra.Safeable

/-- Constant-acceleration flight with elapsed advisory time in the fourth coordinate. -/
noncomputable def flight (initial : Encounter) (rv a clock t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (initial.r - rv * t, initial.h - displacement a initial.v t, initial.v + a * t, clock + t)

/-- The clocked constant-acceleration path solves the original four-dimensional ODE. -/
theorem flight_derivative (initial : Encounter) (rv a clock t : ℝ) :
    HasDerivAt (flight initial rv a clock)
      (motionClockedODE rv a (flight initial rv a clock t)) t := by
  change HasDerivAt (fun s => (initial.r - rv * s,
    initial.h - (a / 2 * s ^ 2 + initial.v * s), initial.v + a * s, clock + s))
    (-rv, -(initial.v + a * t), a, 1) t
  convert! (((hasDerivAt_const t initial.r).sub ((hasDerivAt_id t).const_mul rv)).prodMk
    (((hasDerivAt_const t initial.h).sub
      ((((hasDerivAt_id t).pow 2).const_mul (a / 2)).add
        ((hasDerivAt_id t).const_mul initial.v))).prodMk
      (((hasDerivAt_const t initial.v).add ((hasDerivAt_id t).const_mul a)).prodMk
        ((hasDerivAt_const t clock).add (hasDerivAt_id t))))) using 1
  ext <;> simp
  ring

/-- Compliance and the clock bound hold throughout this exact flight, not just at its end. -/
theorem flight_evolution (initial : Encounter) (advisory : TwoSidedAdvisory)
    (rv alo aup a T : ℝ) (duration : Duration)
    (domain : ∀ t ∈ Set.Icc 0 T,
      t ≤ duration.val ∧ advisory.lowerAdvisory.IsSatisfiedLo (initial.v + a * t) a alo ∧
        advisory.upperAdvisory.IsSatisfiedUp (initial.v + a * t) a aup) :
    IsEvolution (flight initial rv a 0) (Evolvable.denotation (motionClockedODE rv a))
      (domainClocked alo aup (.bounded duration) a advisory)
      (initial.r, initial.h, initial.v, 0) T := by
  refine ⟨by simp [flight, displacement], ?_,
    fun t _ => (flight_derivative initial rv a 0 t).hasDerivWithinAt⟩
  simpa [flight, domainClocked, TimeHorizon.includes] using domain

private theorem bind_mem {α β : Type} (p : SetM α) (f : α → SetM β)
    (x : α) (y : β) (hx : x ∈ SetM.run p) (hy : y ∈ SetM.run (f x)) :
    y ∈ SetM.run (p >>= f) :=
  Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hy⟩⟩

/-- Zero outer iterations preserve the initial encounter, advisory, and clock. -/
theorem zero_iterations (rp hp rv alo aup : ℝ) (duration : Duration) (vloEx vupEx : ℝ)
    (initial : Encounter) (advisory : TwoSidedAdvisory) (clock : ℝ) :
    ({ encounter := initial, advisory := advisory, t := clock } : TimedResult) ∈
      SetM.run (safeableResponseProg rp hp rv alo aup duration vloEx vupEx
        initial advisory clock) := by
  unfold safeableResponseProg clockedResponseProg
  apply bind_mem _ _ 0 _ (Set.mem_univ _)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  norm_num only [List.range', List.forIn_nil, pure_bind]
  exact Set.mem_singleton _

/-- Select a safeable advisory, reset the clock, and execute one flight segment. -/
theorem one_round (rp hp rv alo aup : ℝ) (duration : Duration) (vloEx vupEx : ℝ)
    (initial : Encounter) (old advisory : TwoSidedAdvisory) (clock a T : ℝ)
    (safe : advisory.SafeableFor initial rp hp rv alo aup duration 0 vloEx vupEx)
    (hT : 0 ≤ T)
    (evolution : IsEvolution (flight initial rv a 0)
      (Evolvable.denotation (motionClockedODE rv a))
      (domainClocked alo aup (.bounded duration) a advisory)
      (initial.r, initial.h, initial.v, 0) T) :
    ({ encounter := Immediate.arrival initial rv a T, advisory := advisory, t := T } : TimedResult)
      ∈ SetM.run (safeableResponseProg rp hp rv alo aup duration vloEx vupEx
        initial old clock) := by
  unfold safeableResponseProg clockedResponseProg
  apply bind_mem _ _ 1 _ (Set.mem_univ _)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  norm_num only [List.range', List.forIn_cons, List.forIn_nil]
  simp only [bind_assoc]
  apply bind_mem _ _ advisory _ (Set.mem_univ _)
  apply bind_mem _ _ () _ (by exact safe)
  apply bind_mem _ _ 1 _ (Set.mem_univ _)
  norm_num only [List.range', List.forIn_cons, List.forIn_nil]
  simp only [bind_assoc, pure_bind]
  apply bind_mem _ _ a _ (Set.mem_univ _)
  apply bind_mem _ _ (flight initial rv a 0 T) _
    (SemanticODE.mem_evolveSemantic _ _ _ T _ hT evolution)
  change _ ∈ ({_} : Set TimedResult)
  simp [flight, Immediate.arrival, Immediate.flight]

/-- A compliant positive-duration round advances both the advisory clock and horizontal range. -/
theorem positive_duration_run (rp hp rv alo aup : ℝ) (duration : Duration)
    (vloEx vupEx : ℝ) (initial : Encounter) (old advisory : TwoSidedAdvisory)
    (clock a T : ℝ) (hrv : 0 < rv) (hT : 0 < T) (within : T ≤ duration.val)
    (safe : advisory.SafeableFor initial rp hp rv alo aup duration 0 vloEx vupEx)
    (compliance : ∀ t ∈ Set.Icc 0 T,
      advisory.lowerAdvisory.IsSatisfiedLo (initial.v + a * t) a alo ∧
        advisory.upperAdvisory.IsSatisfiedUp (initial.v + a * t) a aup) :
    ∃ result ∈ SetM.run (safeableResponseProg rp hp rv alo aup duration vloEx vupEx
      initial old clock), result.t = T ∧ result.encounter.r < initial.r := by
  refine ⟨⟨⟨Immediate.arrival initial rv a T, advisory⟩, T⟩,
    one_round rp hp rv alo aup duration vloEx vupEx initial old advisory clock a T safe hT.le
      (flight_evolution initial advisory rv alo aup a T duration
        (fun t ht => ⟨ht.2.trans within, compliance t ht⟩)), rfl, ?_⟩
  exact Immediate.positive_duration_changes_range initial rv a T hrv hT

end ACASX.Extra.Safeable
