import CPSLib.Examples.ACASX.Structured.Proof

/-!
# ACASX (STTT17): proofs of the sanity claims of the hybrid models

This file imports the proofs of the claims of the hybrid models (`Structured/Proof.lean`), for
their closed-form flights and controller lemmas, not a `Challenge.lean`.

- Reachability (`*_canReach_display`): from a receding encounter the controller displays the
  advisory in its first decision. Every advisory is safe there (`loSafeFor_receding`).
- The safety tests are needed (`*_testNeeded`): without the test, the controller may display an
  advisory that keeps the ownship flying towards the intruder. The model then ends in an NMAC
  after the time `D`. Models 4 and 5 need a horizon longer than `0` for this.
  - Models 1 to 4: a descent `{down, 0}` while the ownship descends towards an intruder below
    (`descending`).
  - Model 5: its region requires a safe strengthening `{w, vloEx}`, so the run starts at the end
    of a horizon, in a direction `w` that `vloEx` does not point against (`approaching`). The
    ownship flies towards the intruder at the advisory's targets, and the strengthening turns it
    away in time (`loSafeFor_of_margin`). Without the test, the controller displays the same
    advisory again with a new horizon, and the ownship flies on into the intruder.
-/

noncomputable section

open CPSLib

namespace ACASX.Structured

/-! ## Specifications -/

/-- No NMAC in a state of Models 2, 4 and 5: the encounter with its delay or clock. -/
def NoNMACOf (rp hp : ℝ) : Encounter × ℝ → Prop
  | (encounter, _) => NoNMAC rp hp encounter

/-- Model 2's safety test: `advisory` is safe once the new delay `delay` has run out. -/
def DelayedTest (rp hp rv alo ad delay : ℝ) (advisory : Advisory) : Encounter × ℝ → Prop
  | (encounter, _) => advisory.DelayedSafeFor encounter rp hp rv alo ad delay

/-- Model 4's safety test: `advisory` is safe for a whole horizon. -/
def BoundedTest (rp hp rv alo aup : ℝ) (limit : TimeHorizon) (advisory : ConsistentAdvisory) :
    Encounter × ℝ → Prop
  | (encounter, _) => advisory.SafeForWithin encounter rp hp rv alo aup limit 0

/-- Model 5's safety test: `advisory` is safeable for a whole horizon. -/
def SafeableTest (rp hp rv alo aup : ℝ) (duration : Duration) (vloEx vupEx : ℝ)
    (advisory : ConsistentAdvisory) : Encounter × ℝ → Prop
  | (encounter, _) => advisory.SafeableFor encounter rp hp rv alo aup duration 0 vloEx vupEx

/-- Model 1's cycle without the safety test: ACAS X keeps the advisory or displays any other,
and the pilot follows it. -/
def immediateUnchecked (alo : ℝ) : Controller Unit Encounter (Command Advisory) :=
  fun _ c encounter _ => do
    let mut advisory := c.advisory
    let replace ← choose Bool
    if replace then
      advisory ← choose Advisory
    let a ← choose ℝ
    unless advisory.IsSatisfiedLo encounter.v a alo do abort
    return { advisory, a }

/-- Model 2's cycle without the safety test. -/
def delayedUnchecked (alo ad δ ε : ℝ) : Controller Unit (Encounter × ℝ) DelayedCommand :=
  fun _ c (encounter, d) _ => do
    let mut (advisory, d) := (c.advisory, d)
    let replace ← choose Bool
    if replace then
      advisory ← choose Advisory
      d ← chooseFrom {δ, δ + ε}
    let a ← choose ℝ
    unless -ad ≤ advisory.direction.sign * a do abort
    unless 0 ≤ d ∨ advisory.IsSatisfiedLo encounter.v a alo do abort
    return { advisory, a, delay := d }

/-- Model 3's cycle without the safety test. -/
def twoSidedUnchecked (alo aup : ℝ) : Controller Unit Encounter (Command ConsistentAdvisory) :=
  fun _ c encounter _ => do
    let mut advisory := c.advisory
    let replace ← choose Bool
    if replace then
      advisory ← choose ConsistentAdvisory
    let a ← choose ℝ
    unless advisory.IsSatisfied encounter.v a alo aup do abort
    return { advisory, a }

/-- The cycle of Models 4 and 5 without the safety test. -/
def clockedUnchecked (alo aup : ℝ) : Controller Unit (Encounter × ℝ) ClockedCommand :=
  fun _ c (encounter, clock) _ =>
    clockedController alo aup (fun _ _ => True) c.advisory encounter clock

/-! ## Configurations and flows -/

/-- An advisory that is safe if followed forever is safe for every horizon. -/
theorem loSafeForWithin_of_loSafeFor {rp hp rv alo : ℝ} {advisory : Advisory}
    {encounter : Encounter} (limit : TimeHorizon) (t : ℝ)
    (h : advisory.LoSafeFor encounter rp hp rv alo) :
    advisory.LoSafeForWithin encounter rp hp rv alo limit t :=
  fun tn hn hA => h tn hn hA.2

theorem delayedSafeFor_receding {rp hp rv alo : ℝ} (hBounds : Bounds rp hp rv alo)
    (advisory : Advisory) (ad delay : ℝ) :
    advisory.DelayedSafeFor (receding rp) rp hp rv alo ad delay := by
  have hr : (receding rp).r < -rp := by
    change -(rp + 1) < -rp
    linarith
  intro t hn hd vd
  dsimp only
  intro hCase
  left
  rcases hCase with ⟨ht, _, _⟩ | ⟨_, hA⟩
  · exact separated_of_behind hBounds hr ht
  · have h := Scalar.A_time_nonneg alo _ _ _ _ _ hBounds.2.2.2 hA
    exact separated_of_behind hBounds hr (by linarith [le_max_left 0 delay])

theorem safeableFor_receding {rp hp rv alo aup : ℝ} (hBounds : Bounds rp hp rv alo)
    (advisory : TwoSidedAdvisory) (duration : Duration) (vloEx vupEx : ℝ) :
    advisory.SafeableFor (receding rp) rp hp rv alo aup duration 0 vloEx vupEx := by
  refine Or.inl ⟨loSafeForWithin_of_loSafeFor _ _ (loSafeFor_receding hBounds _),
    fun hn vn _ => loSafeFor_of_behind hBounds _ ?_⟩
  change -(rp + 1) - rv * (duration.val - 0) < -rp
  nlinarith [hBounds.2.2.1, duration.2]

/-- Staying where one is solves every ODE. -/
theorem stay_isEvolution {D S : Type} [Evolvable D S] (ode : D) (domain : S → Prop) (s : S)
    (h : domain s) : IsEvolution (fun _ => s) (Evolvable.denotation ode) domain s 0 :=
  ⟨rfl, fun _ _ => h, Evolvable.zero_duration ode s⟩

/-- The pilot can follow every consistent two-sided advisory: `0` at or beyond the lower target,
towards it by `alo` short of it. -/
theorem exists_isSatisfied {alo aup : ℝ} (haup : alo ≤ aup) (advisory : ConsistentAdvisory)
    (v : ℝ) : ∃ a, advisory.IsSatisfied v a alo aup := by
  by_cases hv : advisory.direction.sign * advisory.lower ≤ advisory.direction.sign * v
  · exact ⟨0, Or.inl hv, Or.inr (by simp [TwoSidedAdvisory.upperAdvisory])⟩
  · refine ⟨advisory.direction.sign * alo, Or.inr (sign_mul_sign_mul _ _).ge,
      Or.inl ⟨(lt_of_not_ge hv).le.trans advisory.consistent, ?_⟩⟩
    exact (sign_mul_sign_mul _ _).trans_le haup

/-! ## New advisories can be displayed -/

theorem immediate_canReach_display (rp hp rv alo : ℝ) (hBounds : Bounds rp hp rv alo)
    (advisory : Advisory) :
    (immediate rp hp rv alo).CanReach
      (pre := fun x => x.command.advisory.LoSafeFor x.state rp hp rv alo)
      (trigger := fun x => advisory.LoSafeFor x.state rp hp rv alo)
      (goal := fun x => x.command.advisory = advisory) := by
  refine HybridModel.CanReach.of_everywhere (fun y hy => ?_)
    ⟨⟨(), ⟨advisory, 0⟩, receding rp, 0⟩, loSafeFor_receding hBounds _, _,
      (immediate rp hp rv alo).mem_program_self _, loSafeFor_receding hBounds _⟩
  obtain ⟨k, c, s, t⟩ := y
  let c' : Command Advisory := { advisory, a := advisory.direction.sign * alo }
  have hFollow : c'.advisory.IsSatisfiedLo s.v c'.a alo := Or.inr (sign_mul_sign_mul _ _).ge
  have hStep := (immediate rp hp rv alo).mem_step_of_evolution ⟨k, c, s, t⟩ (c := c')
    (Set.mem_singleton _) (mem_immediateController.mpr ⟨Or.inr hy, hFollow⟩) le_rfl ()
    (stay_isEvolution _ _ s trivial) (fun _ _ => hFollow)
  exact ⟨_, (immediate rp hp rv alo).mem_program_step
    ((immediate rp hp rv alo).mem_program_self _) hStep, rfl⟩

theorem delayed_canReach_display (rp hp rv alo ad δ : ℝ) (ε : PosReal)
    (hBounds : Bounds rp hp rv alo) (advisory : Advisory) (delay : ℝ)
    (hDelay : delay = δ ∨ delay = δ + ε) :
    (delayed rp hp rv alo ad δ ε).CanReach
      (pre := fun x => DelayedRegion rp hp rv alo ad x.command.advisory x.state)
      (trigger := fun x => DelayedTest rp hp rv alo ad delay advisory x.state)
      (goal := fun x => x.command.advisory = advisory ∧ x.command.delay = delay) := by
  refine HybridModel.CanReach.of_everywhere (fun y hy => ?_)
    ⟨⟨(), ⟨⟨advisory, 0⟩, 0⟩, (receding rp, delay), 0⟩, delayedSafeFor_receding hBounds _ _ _,
      _, (delayed rp hp rv alo ad δ ε).mem_program_self _,
      delayedSafeFor_receding hBounds _ _ _⟩
  obtain ⟨k, c, ⟨s, d⟩, t⟩ := y
  let c' : DelayedCommand :=
    { advisory, a := advisory.direction.sign * max alo (-ad), delay }
  have hAcc : c'.advisory.direction.sign * c'.a = max alo (-ad) := sign_mul_sign_mul _ _
  have hFollow : c'.advisory.IsSatisfiedLo s.v c'.a alo := Or.inr (hAcc ▸ le_max_left _ _)
  have hStep := (delayed rp hp rv alo ad δ ε).mem_step_of_evolution ⟨k, c, (s, d), t⟩
    (c := c') (Set.mem_singleton _)
    (mem_delayedController.mpr ⟨Or.inr ⟨hDelay, hy⟩, hAcc ▸ le_max_right _ _, Or.inr hFollow⟩)
    le_rfl () (stay_isEvolution _ _ (s, delay) trivial)
    (fun _ hτ => ⟨hτ.2.trans ε.2.le, Or.inr hFollow⟩)
  exact ⟨_, (delayed rp hp rv alo ad δ ε).mem_program_step
    ((delayed rp hp rv alo ad δ ε).mem_program_self _) hStep, rfl, rfl⟩

theorem twoSided_canReach_display (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (hBounds : Bounds rp hp rv alo) (advisory : ConsistentAdvisory) :
    (twoSided rp hp rv alo aup haup).CanReach
      (pre := fun x => x.command.advisory.SafeFor x.state rp hp rv alo aup)
      (trigger := fun x => advisory.SafeFor x.state rp hp rv alo aup)
      (goal := fun x => x.command.advisory = advisory) := by
  refine HybridModel.CanReach.of_everywhere (fun y hy => ?_)
    ⟨⟨(), ⟨advisory, 0⟩, receding rp, 0⟩, Or.inl (loSafeFor_receding hBounds _), _,
      (twoSided rp hp rv alo aup haup).mem_program_self _,
      Or.inl (loSafeFor_receding hBounds _)⟩
  obtain ⟨k, c, s, t⟩ := y
  obtain ⟨a, hFollow⟩ := exists_isSatisfied haup advisory s.v
  have hStep := (twoSided rp hp rv alo aup haup).mem_step_of_evolution ⟨k, c, s, t⟩
    (c := { advisory, a }) (Set.mem_singleton _)
    (mem_twoSidedController.mpr ⟨Or.inr hy, hFollow⟩) le_rfl ()
    (stay_isEvolution _ _ s trivial) (fun _ _ => hFollow)
  exact ⟨_, (twoSided rp hp rv alo aup haup).mem_program_step
    ((twoSided rp hp rv alo aup haup).mem_program_self _) hStep, rfl⟩

theorem bounded_canReach_display (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (limit : TimeHorizon) (hBounds : Bounds rp hp rv alo) (advisory : ConsistentAdvisory) :
    (bounded rp hp rv alo aup haup limit).CanReach
      (pre := fun x => BoundedRegion rp hp rv alo aup limit x.command.advisory x.state)
      (trigger := fun x => BoundedTest rp hp rv alo aup limit advisory x.state)
      (goal := fun x => x.command.advisory = advisory ∧ x.command.clock = 0) := by
  have hSafe : advisory.SafeForWithin (receding rp) rp hp rv alo aup limit 0 :=
    Or.inl (loSafeForWithin_of_loSafeFor _ _ (loSafeFor_receding hBounds _))
  refine HybridModel.CanReach.of_everywhere (fun y hy => ?_)
    ⟨⟨(), ⟨⟨advisory, 0⟩, 0⟩, (receding rp, 0), 0⟩, ⟨includes_zero limit, hSafe⟩, _,
      (bounded rp hp rv alo aup haup limit).mem_program_self _, hSafe⟩
  obtain ⟨k, c, ⟨s, clock⟩, t⟩ := y
  obtain ⟨a, hFollow⟩ := exists_isSatisfied haup advisory s.v
  have hStep := (bounded rp hp rv alo aup haup limit).mem_step_of_evolution
    ⟨k, c, (s, clock), t⟩ (c := { advisory, a, clock := 0 }) (Set.mem_singleton _)
    ((mem_clockedController (Safe := fun encounter advisory =>
      advisory.SafeForWithin encounter rp hp rv alo aup limit 0)).mpr
      ⟨Or.inr ⟨hy, rfl⟩, hFollow⟩) le_rfl ()
    (stay_isEvolution _ _ (s, 0) trivial)
    (fun _ _ => ⟨includes_zero limit, hFollow⟩)
  exact ⟨_, (bounded rp hp rv alo aup haup limit).mem_program_step
    ((bounded rp hp rv alo aup haup limit).mem_program_self _) hStep, rfl, rfl⟩

theorem safeable_canReach_display (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (duration : Duration) (vloEx vupEx : ℝ) (hBounds : Bounds rp hp rv alo)
    (advisory : ConsistentAdvisory) :
    (safeable rp hp rv alo aup haup duration vloEx vupEx).CanReach
      (pre := fun x =>
        SafeableRegion rp hp rv alo aup duration vloEx vupEx x.command.advisory x.state)
      (trigger := fun x => SafeableTest rp hp rv alo aup duration vloEx vupEx advisory x.state)
      (goal := fun x => x.command.advisory = advisory ∧ x.command.clock = 0) := by
  have hSafe := safeableFor_receding (aup := aup) hBounds advisory.toTwoSidedAdvisory duration
    vloEx vupEx
  refine HybridModel.CanReach.of_everywhere (fun y hy => ?_)
    ⟨⟨(), ⟨⟨advisory, 0⟩, 0⟩, (receding rp, 0), 0⟩, ⟨duration.2, hSafe⟩, _,
      (safeable rp hp rv alo aup haup duration vloEx vupEx).mem_program_self _, hSafe⟩
  obtain ⟨k, c, ⟨s, clock⟩, t⟩ := y
  obtain ⟨a, hFollow⟩ := exists_isSatisfied haup advisory s.v
  have hStep := (safeable rp hp rv alo aup haup duration vloEx vupEx).mem_step_of_evolution
    ⟨k, c, (s, clock), t⟩ (c := { advisory, a, clock := 0 }) (Set.mem_singleton _)
    ((mem_clockedController (Safe := fun encounter advisory =>
      advisory.SafeableFor encounter rp hp rv alo aup duration 0 vloEx vupEx)).mpr
      ⟨Or.inr ⟨hy, rfl⟩, hFollow⟩) le_rfl ()
    (stay_isEvolution _ _ (s, 0) trivial)
    (fun _ _ => ⟨includes_zero (.bounded duration), hFollow⟩)
  exact ⟨_, (safeable rp hp rv alo aup haup duration vloEx vupEx).mem_program_step
    ((safeable rp hp rv alo aup haup duration vloEx vupEx).mem_program_self _) hStep, rfl, rfl⟩

/-! ## The safety tests are needed -/

theorem mem_immediateUnchecked {alo : ℝ} {k : Unit} {c₀ c : Command Advisory}
    {encounter : Encounter} {t : ℝ} :
    c ∈ SetM.run (immediateUnchecked alo k c₀ encounter t) ↔
      c.advisory.IsSatisfiedLo encounter.v c.a alo := by
  obtain ⟨adv, a⟩ := c
  simp only [immediateUnchecked, bind_pure_comp, map_eq_bind_pure_comp, abort_bind,
    mem_run_bind, mem_run_choose, mem_run_ite, mem_run_pure, Command.mk.injEq,
    mem_run_abort, and_false, or_false, true_and, Bool.exists_bool,
    Bool.false_eq_true, false_and, false_or, not_false_eq_true, not_true_eq_false]
  constructor
  · rintro (⟨x, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩) <;> exact h
  · exact fun h => Or.inr ⟨adv, a, h, rfl, rfl⟩

theorem mem_twoSidedUnchecked {alo aup : ℝ} {k : Unit} {c₀ c : Command ConsistentAdvisory}
    {encounter : Encounter} {t : ℝ} :
    c ∈ SetM.run (twoSidedUnchecked alo aup k c₀ encounter t) ↔
      c.advisory.IsSatisfied encounter.v c.a alo aup := by
  obtain ⟨adv, a⟩ := c
  simp only [twoSidedUnchecked, bind_pure_comp, map_eq_bind_pure_comp, abort_bind,
    mem_run_bind, mem_run_choose, mem_run_ite, mem_run_pure, Command.mk.injEq,
    mem_run_abort, and_false, or_false, true_and, Bool.exists_bool,
    Bool.false_eq_true, false_and, false_or, not_false_eq_true, not_true_eq_false]
  constructor
  · rintro (⟨x, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩) <;> exact h
  · exact fun h => Or.inr ⟨adv, a, h, rfl, rfl⟩

theorem mem_delayedUnchecked {alo ad δ ε : ℝ} {k : Unit} {c₀ c : DelayedCommand}
    {encounter : Encounter} {d t : ℝ} :
    c ∈ SetM.run (delayedUnchecked alo ad δ ε k c₀ (encounter, d) t) ↔
      ((c.advisory = c₀.advisory ∧ c.delay = d) ∨ (c.delay = δ ∨ c.delay = δ + ε)) ∧
        -ad ≤ c.advisory.direction.sign * c.a ∧
        (0 ≤ c.delay ∨ c.advisory.IsSatisfiedLo encounter.v c.a alo) := by
  obtain ⟨⟨adv, a⟩, delay⟩ := c
  simp only [delayedUnchecked, bind_pure_comp, map_eq_bind_pure_comp, abort_bind,
    mem_run_bind, mem_run_choose, mem_run_ite, mem_run_pure,
    mem_run_abort, and_false, or_false, true_and, Bool.exists_bool,
    Bool.false_eq_true, false_and, false_or, not_false_eq_true, not_true_eq_false,
    DelayedCommand.mk.injEq, Command.mk.injEq]
  constructor
  · rintro (⟨x, hAcc, hTest, ⟨rfl, rfl⟩, rfl⟩ | ⟨x, y, hy, z, hAcc, hTest, ⟨rfl, rfl⟩, rfl⟩)
    · exact ⟨Or.inl ⟨rfl, rfl⟩, hAcc, hTest⟩
    · exact ⟨Or.inr hy, hAcc, hTest⟩
  · rintro ⟨⟨rfl, rfl⟩ | hy, hAcc, hTest⟩
    · exact Or.inl ⟨a, hAcc, hTest, ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨adv, delay, hy, a, hAcc, hTest, ⟨rfl, rfl⟩, rfl⟩

/-- The ownship descends at `alo * D` towards an intruder `hp + alo * D²` below. Flying on for
`D`, it comes within `hp` of the intruder just when the intruder arrives. -/
def descending (hp rv alo D : ℝ) : Encounter := ⟨rv * D, -hp - alo * D ^ 2, -(alo * D)⟩

/-- A climb advisory keeps the descending ownship above the intruder: accelerating up by `alo`,
it loses at most `alo * D² / 2` of altitude. -/
theorem loSafeFor_descending {rp hp rv alo D : ℝ} (hBounds : Bounds rp hp rv alo) (hD : 0 < D) :
    (⟨.up, 0⟩ : Advisory).LoSafeFor (descending hp rv alo D) rp hp rv alo := by
  have halo := hBounds.2.2.2
  have hShort : (⟨.up, 0⟩ : Advisory).shortfallOf (descending hp rv alo D).v = alo * D := by
    simp only [Advisory.shortfallOf, descending, Direction.sign, one_mul, zero_sub, neg_neg]
    exact max_eq_right (by positivity)
  intro t hn hA
  right
  change (1 : ℝ) * ((-hp - alo * D ^ 2) - hn) < -hp
  dsimp only [Advisory.DisplacementLo] at hA
  rw [hShort] at hA
  rcases hA with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
  · simp only [displacement, descending, Direction.sign]
    nlinarith [sq_nonneg (t - D), mul_pos halo hD, mul_nonneg halo.le (sq_nonneg (t - D))]
  · have hDiv : (alo * D) ^ 2 / (2 * alo) = alo * D ^ 2 / 2 := by
      field_simp
    simp only [Direction.sign, one_mul, hDiv]
    nlinarith [mul_pos halo (pow_pos hD 2)]

/-- Flying on for `D`, the descending ownship meets the intruder. -/
theorem descending_nmac {rp hp rv alo : ℝ} (hBounds : Bounds rp hp rv alo) (D : ℝ) :
    ¬ NoNMAC rp hp (flightAt rv 0 (descending hp rv alo D) D) := by
  change ¬ (rp < |rv * D - rv * D| ∨
    hp < |(-hp - alo * D ^ 2) - (0 / 2 * D ^ 2 + -(alo * D) * D)|)
  have hh : (-hp - alo * D ^ 2) - (0 / 2 * D ^ 2 + -(alo * D) * D) = -hp := by ring
  rw [sub_self, abs_zero, hh, abs_neg, abs_of_pos hBounds.2.1]
  rintro (h | h) <;> linarith [hBounds.1]

/-- A descent advisory with target `0` is followed whenever the ownship descends. -/
theorem isSatisfiedLo_down {v a alo : ℝ} (hv : v ≤ 0) :
    (⟨.down, 0⟩ : Advisory).IsSatisfiedLo v a alo :=
  Or.inl (by change (-1 : ℝ) * 0 ≤ -1 * v; linarith)

/-- The descending ownship flying on keeps descending. -/
theorem descending_v_nonpos {hp rv alo D : ℝ} (halo : 0 < alo) (hD : 0 ≤ D) (t : ℝ) :
    (flightAt rv 0 (descending hp rv alo D) t).v ≤ 0 := by
  change -(alo * D) + 0 * t ≤ 0
  nlinarith [mul_nonneg halo.le hD]

/-- A two-sided descent advisory with both targets `0`. -/
def descentAdvisory : ConsistentAdvisory := ⟨⟨.down, 0, 0⟩, le_rfl⟩

theorem isSatisfied_descent {v alo aup : ℝ} (hv : v ≤ 0) :
    descentAdvisory.IsSatisfied v 0 alo aup :=
  ⟨isSatisfiedLo_down hv, Or.inr (by change (-1 : ℝ) * 0 ≤ 0; norm_num)⟩

theorem immediate_testNeeded (rp hp rv alo : ℝ) (hBounds : Bounds rp hp rv alo) :
    (immediate rp hp rv alo).ControllerNeeded
      (pre := fun x => x.command.advisory.LoSafeFor x.state rp hp rv alo)
      (post := fun x => NoNMAC rp hp x.state)
      (relaxed := immediateUnchecked alo) := by
  have hRelaxes : ∀ k c s t, SetM.run ((immediate rp hp rv alo).controller k c s t) ⊆
      SetM.run (immediateUnchecked alo k c s t) :=
    fun _ _ _ _ _ hc => mem_immediateUnchecked.mpr (mem_immediateController.mp hc).2
  refine ⟨hRelaxes, ?_⟩
  let m : TriggeredModel (flightPlant Advisory rv) Unit := { immediate rp hp rv alo with
    controller := immediateUnchecked alo
    controller_total := fun k c s t =>
      ((immediate rp hp rv alo).controller_total k c s t).mono (hRelaxes k c s t) }
  let x₀ : Config Unit (Command Advisory) Encounter :=
    ⟨(), ⟨⟨.up, 0⟩, 0⟩, descending hp rv alo 1, 0⟩
  have hc : (⟨⟨.down, 0⟩, 0⟩ : Command Advisory) ∈
      SetM.run (immediateUnchecked alo () x₀.command x₀.state x₀.time) :=
    mem_immediateUnchecked.mpr (isSatisfiedLo_down (by
      change -(alo * 1) ≤ 0
      linarith [hBounds.2.2.2]))
  have hStep := m.mem_step_of_evolution x₀ (Set.mem_singleton _) hc zero_le_one ()
    (flight_isEvolution rv 0 _ _ 1 fun _ _ => trivial)
    (fun t _ => isSatisfiedLo_down (descending_v_nonpos hBounds.2.2.2 zero_le_one t))
  exact ⟨x₀, loSafeFor_descending hBounds one_pos, _,
    m.mem_program_step (m.mem_program_self x₀) hStep, descending_nmac hBounds 1⟩

theorem delayed_testNeeded (rp hp rv alo ad δ : ℝ) (ε : PosReal)
    (hBounds : Bounds rp hp rv alo) (had : 0 ≤ ad) :
    (delayed rp hp rv alo ad δ ε).ControllerNeeded
      (pre := fun x => DelayedRegion rp hp rv alo ad x.command.advisory x.state)
      (post := fun x => NoNMACOf rp hp x.state)
      (relaxed := delayedUnchecked alo ad δ ε) := by
  have hRelaxes : ∀ k c s t, SetM.run ((delayed rp hp rv alo ad δ ε).controller k c s t) ⊆
      SetM.run (delayedUnchecked alo ad δ ε k c s t) := by
    rintro k c ⟨s, d⟩ t c' hc
    obtain ⟨hChoice, hAcc, hTest⟩ := mem_delayedController.mp hc
    exact mem_delayedUnchecked.mpr ⟨hChoice.imp id fun h => h.1, hAcc, hTest⟩
  refine ⟨hRelaxes, ?_⟩
  let m : TriggeredModel (delayPlant rv) Unit := { delayed rp hp rv alo ad δ ε with
    controller := delayedUnchecked alo ad δ ε
    controller_total := fun k c s t =>
      ((delayed rp hp rv alo ad δ ε).controller_total k c s t).mono (hRelaxes k c s t) }
  let x₀ : Config Unit DelayedCommand (Encounter × ℝ) :=
    ⟨(), ⟨⟨⟨.up, 0⟩, 0⟩, 0⟩, (descending hp rv alo ε, 0), 0⟩
  have hc : (⟨⟨⟨.down, 0⟩, 0⟩, δ⟩ : DelayedCommand) ∈
      SetM.run (delayedUnchecked alo ad δ ε () x₀.command x₀.state x₀.time) :=
    mem_delayedUnchecked.mpr ⟨Or.inr (Or.inl rfl), by change -ad ≤ -1 * 0; linarith,
      Or.inr (isSatisfiedLo_down (by
        change -(alo * ε) ≤ 0
        nlinarith [hBounds.2.2.2, ε.2]))⟩
  have hStep := m.mem_step_of_evolution x₀ (Set.mem_singleton _) hc ε.2.le ()
    (delayFlight_isEvolution rv 0 _ (descending hp rv alo ε) δ ε fun _ _ => trivial)
    (fun t ht => ⟨ht.2,
      Or.inr (isSatisfiedLo_down (descending_v_nonpos hBounds.2.2.2 ε.2.le t))⟩)
  refine ⟨x₀, ?_, _, m.mem_program_step (m.mem_program_self x₀) hStep,
    descending_nmac hBounds ε⟩
  change Advisory.DelayedSafeFor _ (descending hp rv alo ε) rp hp rv alo ad 0
  rw [Representation.delayedSafeFor_iff, Scalar.delayed_nonpos _ _ _ _ _ _ _ _ _ _ _
    hBounds.2.2.2 le_rfl, ← Representation.loSafeFor_iff]
  exact loSafeFor_descending hBounds ε.2

theorem twoSided_testNeeded (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (hBounds : Bounds rp hp rv alo) :
    (twoSided rp hp rv alo aup haup).ControllerNeeded
      (pre := fun x => x.command.advisory.SafeFor x.state rp hp rv alo aup)
      (post := fun x => NoNMAC rp hp x.state)
      (relaxed := twoSidedUnchecked alo aup) := by
  have hRelaxes : ∀ k c s t, SetM.run ((twoSided rp hp rv alo aup haup).controller k c s t) ⊆
      SetM.run (twoSidedUnchecked alo aup k c s t) :=
    fun _ _ _ _ _ hc => mem_twoSidedUnchecked.mpr (mem_twoSidedController.mp hc).2
  refine ⟨hRelaxes, ?_⟩
  let m : TriggeredModel (flightPlant ConsistentAdvisory rv) Unit :=
    { twoSided rp hp rv alo aup haup with
      controller := twoSidedUnchecked alo aup
      controller_total := fun k c s t =>
        ((twoSided rp hp rv alo aup haup).controller_total k c s t).mono (hRelaxes k c s t) }
  let x₀ : Config Unit (Command ConsistentAdvisory) Encounter :=
    ⟨(), ⟨⟨⟨.up, 0, 0⟩, le_rfl⟩, 0⟩, descending hp rv alo 1, 0⟩
  have hc : (⟨descentAdvisory, 0⟩ : Command ConsistentAdvisory) ∈
      SetM.run (twoSidedUnchecked alo aup () x₀.command x₀.state x₀.time) :=
    mem_twoSidedUnchecked.mpr (isSatisfied_descent (by
      change -(alo * 1) ≤ 0
      linarith [hBounds.2.2.2]))
  have hStep := m.mem_step_of_evolution x₀ (Set.mem_singleton _) hc zero_le_one ()
    (flight_isEvolution rv 0 _ _ 1 fun _ _ => trivial)
    (fun t _ => isSatisfied_descent (descending_v_nonpos hBounds.2.2.2 zero_le_one t))
  exact ⟨x₀, Or.inl (loSafeFor_descending hBounds one_pos), _,
    m.mem_program_step (m.mem_program_self x₀) hStep, descending_nmac hBounds 1⟩

theorem bounded_testNeeded (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (limit : TimeHorizon)
    (hBounds : Bounds rp hp rv alo) (hLimit : limit ≠ .bounded ⟨0, le_rfl⟩) :
    (bounded rp hp rv alo aup haup limit).ControllerNeeded
      (pre := fun x => BoundedRegion rp hp rv alo aup limit x.command.advisory x.state)
      (post := fun x => NoNMACOf rp hp x.state)
      (relaxed := clockedUnchecked alo aup) := by
  obtain ⟨D, hD, hIncludes⟩ :
      ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Set.Icc 0 D, limit.includes 0 (0 + t) := by
    cases limit with
    | unlimited => exact ⟨1, one_pos, fun _ _ => trivial⟩
    | bounded duration =>
      have hPos : 0 < duration.val := lt_of_le_of_ne duration.2
        fun h => hLimit (congrArg TimeHorizon.bounded (Subtype.ext h.symm))
      refine ⟨duration.val, hPos, fun t ht => ?_⟩
      change 0 + t ≤ duration.val - 0
      linarith [ht.2]
  have hRelaxes : ∀ k c s t,
      SetM.run ((bounded rp hp rv alo aup haup limit).controller k c s t) ⊆
        SetM.run (clockedUnchecked alo aup k c s t) := by
    rintro k c ⟨s, clock⟩ t c' hc
    obtain ⟨hChoice, hFollow⟩ := (mem_clockedController (Safe := fun encounter advisory =>
      advisory.SafeForWithin encounter rp hp rv alo aup limit 0)).mp hc
    exact (mem_clockedController (Safe := fun _ _ => True)).mpr
      ⟨hChoice.imp id fun h => ⟨trivial, h.2⟩, hFollow⟩
  refine ⟨hRelaxes, ?_⟩
  let m : TriggeredModel (clockedPlant rv) Unit := { bounded rp hp rv alo aup haup limit with
    controller := clockedUnchecked alo aup
    controller_total := fun k c s t =>
      ((bounded rp hp rv alo aup haup limit).controller_total k c s t).mono
        (hRelaxes k c s t) }
  let x₀ : Config Unit ClockedCommand (Encounter × ℝ) :=
    ⟨(), ⟨⟨⟨⟨.up, 0, 0⟩, le_rfl⟩, 0⟩, 0⟩, (descending hp rv alo D, 0), 0⟩
  have hc : (⟨⟨descentAdvisory, 0⟩, 0⟩ : ClockedCommand) ∈
      SetM.run (clockedUnchecked alo aup () x₀.command x₀.state x₀.time) :=
    (mem_clockedController (Safe := fun _ _ => True)).mpr ⟨Or.inr ⟨trivial, rfl⟩,
      isSatisfied_descent (by
        change -(alo * D) ≤ 0
        nlinarith [hBounds.2.2.2])⟩
  have hStep := m.mem_step_of_evolution x₀ (Set.mem_singleton _) hc hD.le ()
    (clockedFlight_isEvolution rv 0 _ (descending hp rv alo D) 0 D fun _ _ => trivial)
    (fun t ht => ⟨hIncludes t ht,
      isSatisfied_descent (descending_v_nonpos hBounds.2.2.2 hD.le t)⟩)
  exact ⟨x₀, ⟨includes_zero limit,
    Or.inl (loSafeForWithin_of_loSafeFor _ _ (loSafeFor_descending hBounds hD))⟩, _,
    m.mem_program_step (m.mem_program_self x₀) hStep, descending_nmac hBounds D⟩

/-- A direction in which the target `V` does not point backwards. -/
theorem exists_sign_mul_nonneg (V : ℝ) : ∃ w : Direction, 0 ≤ w.sign * V := by
  rcases le_total 0 V with hV | hV
  · exact ⟨.up, by simp only [Direction.sign, one_mul]; exact hV⟩
  · exact ⟨.down, by simp only [Direction.sign]; linarith⟩

theorem abs_sign (w : Direction) : |w.sign| = 1 := by
  cases w <;> simp [Direction.sign]

/-- The advisory `{w, V}` with `0 ≤ w·V` is safe if followed forever when the ownship moves
towards an intruder on the other side (`w·v ≤ 0`) that is farther than `hp` plus the distance
`(w·v)² / (2·alo)` the ownship covers before it turns. -/
theorem loSafeFor_of_margin {rp hp rv alo V : ℝ} {w : Direction} (halo : 0 < alo)
    (hV : 0 ≤ w.sign * V) {encounter : Encounter} (hv : w.sign * encounter.v ≤ 0)
    (hMargin : w.sign * encounter.h + (w.sign * encounter.v) ^ 2 / (2 * alo) < -hp) :
    (⟨w, V⟩ : Advisory).LoSafeFor encounter rp hp rv alo := by
  obtain ⟨r, h, v⟩ := encounter
  have hs := sign_mul_self w
  have hShort : (⟨w, V⟩ : Advisory).shortfallOf v = w.sign * V - w.sign * v := by
    simp only [Advisory.shortfallOf]
    rw [max_eq_right (by linarith [mul_sub w.sign V v])]
    ring
  intro t hn hA
  right
  change w.sign * (h - hn) < -hp
  change w.sign * h + (w.sign * v) ^ 2 / (2 * alo) < -hp at hMargin
  dsimp only [Advisory.DisplacementLo] at hA
  rw [hShort] at hA
  have hBound : -((w.sign * v) ^ 2 / (2 * alo)) ≤ w.sign * hn := by
    rcases hA with ⟨_, _, rfl⟩ | ⟨ht, rfl⟩
    · have hEq : w.sign * displacement (w.sign * alo) v t = alo / 2 * t ^ 2 + w.sign * v * t := by
        simp only [displacement]
        linear_combination (alo / 2 * t ^ 2) * hs
      have hSq : alo / 2 * t ^ 2 + w.sign * v * t + (w.sign * v) ^ 2 / (2 * alo) =
          (alo * t + w.sign * v) ^ 2 / (2 * alo) := by
        field_simp
        ring
      have : 0 ≤ (alo * t + w.sign * v) ^ 2 / (2 * alo) := by positivity
      rw [hEq]
      linarith
    · have hEq : w.sign * (V * t - w.sign * (w.sign * V - w.sign * v) ^ 2 / (2 * alo)) =
          w.sign * V * t - (w.sign * V - w.sign * v) ^ 2 / (2 * alo) := by
        linear_combination (-((w.sign * V - w.sign * v) ^ 2 / (2 * alo))) * hs
      have hLater : w.sign * V * ((w.sign * V - w.sign * v) / alo) ≤ w.sign * V * t :=
        mul_le_mul_of_nonneg_left ht hV
      have hSq : w.sign * V * ((w.sign * V - w.sign * v) / alo) -
          (w.sign * V - w.sign * v) ^ 2 / (2 * alo) + (w.sign * v) ^ 2 / (2 * alo) =
          (w.sign * V) ^ 2 / (2 * alo) := by
        field_simp
        ring
      have : 0 ≤ (w.sign * V) ^ 2 / (2 * alo) := by positivity
      rw [hEq]
      linarith
  linarith [mul_sub w.sign h hn]

/-- The ownship at vertical rate `alo·D` towards an intruder on the side opposite `w`: flying on,
it meets the intruder after `D`. -/
def approaching (w : Direction) (hp rv alo D : ℝ) : Encounter :=
  ⟨rv * D, -(w.sign * (hp + alo * D ^ 2)), -(w.sign * (alo * D))⟩

/-- The advisory in direction `w` with both targets at the ownship's rate in `approaching`. -/
def approachAdvisory (w : Direction) (alo D : ℝ) : ConsistentAdvisory :=
  ⟨⟨w, -(w.sign * (alo * D)), -(w.sign * (alo * D))⟩, le_rfl⟩

/-- At the end of its horizon, `approachAdvisory` is safeable: the intruder is farther than `hp`,
and the strengthening `{w, vloEx}` turns the ownship away in time. -/
theorem safeableFor_approaching {rp hp rv alo aup vloEx vupEx : ℝ} {w : Direction}
    (hBounds : Bounds rp hp rv alo) (hw : 0 ≤ w.sign * vloEx) (duration : Duration)
    (hD : 0 < duration.val) :
    (approachAdvisory w alo duration.val).SafeableFor (approaching w hp rv alo duration.val)
      rp hp rv alo aup duration duration.val vloEx vupEx := by
  have halo := hBounds.2.2.2
  have hs := sign_mul_self w
  have hShort : (approachAdvisory w alo duration.val).lowerAdvisory.shortfallOf
      (approaching w hp rv alo duration.val).v = 0 := by
    simp [Advisory.shortfallOf, approachAdvisory, approaching, TwoSidedAdvisory.lowerAdvisory]
  have hSep : w.sign * -(w.sign * (hp + alo * duration.val ^ 2)) < -hp := by
    have : w.sign * -(w.sign * (hp + alo * duration.val ^ 2)) = -(hp + alo * duration.val ^ 2) := by
      linear_combination (-(hp + alo * duration.val ^ 2)) * hs
    rw [this]
    nlinarith [mul_pos halo (pow_pos hD 2)]
  left
  refine ⟨fun tn hn ⟨hIncl, hA⟩ => ?_, fun hn vn hEnd => ?_⟩
  · change tn ≤ duration.val - duration.val at hIncl
    dsimp only [Advisory.DisplacementLo] at hA
    rw [hShort, zero_div] at hA
    rcases hA with ⟨h0, hlt, _⟩ | ⟨h0, rfl⟩
    · exact absurd hlt (not_lt.mpr h0)
    · have htn : tn = 0 := by linarith
      subst htn
      right
      change w.sign * (-(w.sign * (hp + alo * duration.val ^ 2)) -
        (-(w.sign * (alo * duration.val)) * 0 - w.sign * 0 ^ 2 / (2 * alo))) < -hp
      simpa using hSep
  · obtain ⟨hA, hV⟩ := hEnd
    dsimp only [Advisory.DisplacementLo] at hA hV
    rw [hShort, zero_div, sub_self] at hA hV
    have hn0 : hn = 0 := by
      rcases hA with ⟨_, hlt, _⟩ | ⟨_, rfl⟩
      · exact absurd hlt (lt_irrefl 0)
      · ring
    have hvn : vn = -(w.sign * (alo * duration.val)) := by
      rcases hV with ⟨_, hlt, _⟩ | ⟨_, rfl⟩
      · exact absurd hlt (lt_irrefl 0)
      · rfl
    subst hn0 hvn
    have hRate : w.sign * -(w.sign * (alo * duration.val)) = -(alo * duration.val) := by
      linear_combination (-(alo * duration.val)) * hs
    have hDiv : (-(alo * duration.val)) ^ 2 / (2 * alo) = alo * duration.val ^ 2 / 2 := by
      field_simp
    refine loSafeFor_of_margin (w := w) halo hw ?_ ?_
    · change w.sign * -(w.sign * (alo * duration.val)) ≤ 0
      rw [hRate]
      linarith [mul_pos halo hD]
    · change w.sign * (-(w.sign * (hp + alo * duration.val ^ 2)) - 0) +
        (w.sign * -(w.sign * (alo * duration.val))) ^ 2 / (2 * alo) < -hp
      rw [sub_zero, hRate, hDiv]
      have : w.sign * -(w.sign * (hp + alo * duration.val ^ 2)) =
          -(hp + alo * duration.val ^ 2) := by
        linear_combination (-(hp + alo * duration.val ^ 2)) * hs
      rw [this]
      nlinarith [mul_pos halo (pow_pos hD 2)]

/-- Flying on for `D`, the approaching ownship meets the intruder. -/
theorem approaching_nmac {rp hp rv alo : ℝ} (hBounds : Bounds rp hp rv alo) (w : Direction)
    (D : ℝ) : ¬ NoNMAC rp hp (flightAt rv 0 (approaching w hp rv alo D) D) := by
  change ¬ (rp < |rv * D - rv * D| ∨
    hp < |-(w.sign * (hp + alo * D ^ 2)) - (0 / 2 * D ^ 2 + -(w.sign * (alo * D)) * D)|)
  have hh : -(w.sign * (hp + alo * D ^ 2)) - (0 / 2 * D ^ 2 + -(w.sign * (alo * D)) * D) =
      -(w.sign * hp) := by ring
  rw [sub_self, abs_zero, hh, abs_neg, abs_mul, abs_sign, one_mul, abs_of_pos hBounds.2.1]
  rintro (h | h) <;> linarith [hBounds.1]

/-- Without acceleration, the pilot follows `approachAdvisory` while the ownship keeps its rate. -/
theorem isSatisfied_approach {w : Direction} {alo aup D v : ℝ}
    (hv : w.sign * -(w.sign * (alo * D)) ≤ w.sign * v) :
    (approachAdvisory w alo D).IsSatisfied v 0 alo aup :=
  ⟨Or.inl hv, Or.inr (by change w.sign * 0 ≤ 0; rw [mul_zero])⟩

theorem safeable_testNeeded (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (duration : Duration)
    (vloEx vupEx : ℝ) (hBounds : Bounds rp hp rv alo) (hDuration : 0 < duration.val) :
    (safeable rp hp rv alo aup haup duration vloEx vupEx).ControllerNeeded
      (pre := fun x =>
        SafeableRegion rp hp rv alo aup duration vloEx vupEx x.command.advisory x.state)
      (post := fun x => NoNMACOf rp hp x.state)
      (relaxed := clockedUnchecked alo aup) := by
  have hRelaxes : ∀ k c s t,
      SetM.run ((safeable rp hp rv alo aup haup duration vloEx vupEx).controller k c s t) ⊆
        SetM.run (clockedUnchecked alo aup k c s t) := by
    rintro k c ⟨s, clock⟩ t c' hc
    obtain ⟨hChoice, hFollow⟩ := (mem_clockedController (Safe := fun encounter advisory =>
      advisory.SafeableFor encounter rp hp rv alo aup duration 0 vloEx vupEx)).mp hc
    exact (mem_clockedController (Safe := fun _ _ => True)).mpr
      ⟨hChoice.imp id fun h => ⟨trivial, h.2⟩, hFollow⟩
  refine ⟨hRelaxes, ?_⟩
  let m : TriggeredModel (clockedPlant rv) Unit :=
    { safeable rp hp rv alo aup haup duration vloEx vupEx with
      controller := clockedUnchecked alo aup
      controller_total := fun k c s t =>
        ((safeable rp hp rv alo aup haup duration vloEx vupEx).controller_total k c s t).mono
          (hRelaxes k c s t) }
  obtain ⟨w, hw⟩ := exists_sign_mul_nonneg vloEx
  let x₀ : Config Unit ClockedCommand (Encounter × ℝ) :=
    ⟨(), ⟨⟨approachAdvisory w alo duration.val, 0⟩, duration.val⟩,
      (approaching w hp rv alo duration.val, duration.val), 0⟩
  have hc : (⟨⟨approachAdvisory w alo duration.val, 0⟩, 0⟩ : ClockedCommand) ∈
      SetM.run (clockedUnchecked alo aup () x₀.command x₀.state x₀.time) :=
    (mem_clockedController (Safe := fun _ _ => True)).mpr
      ⟨Or.inr ⟨trivial, rfl⟩, isSatisfied_approach le_rfl⟩
  have hStep := m.mem_step_of_evolution x₀ (Set.mem_singleton _) hc hDuration.le ()
    (clockedFlight_isEvolution rv 0 _ (approaching w hp rv alo duration.val) 0 duration.val
      fun _ _ => trivial)
    (fun t ht => ⟨by change 0 + t ≤ duration.val - 0; linarith [ht.2],
      isSatisfied_approach (by
        change _ ≤ w.sign * (-(w.sign * (alo * duration.val)) + 0 * t)
        rw [zero_mul, add_zero])⟩)
  exact ⟨x₀, ⟨le_rfl, safeableFor_approaching hBounds hw duration hDuration⟩, _,
    m.mem_program_step (m.mem_program_self x₀) hStep, approaching_nmac hBounds w duration.val⟩

end ACASX.Structured
