import CPSLib.Examples.ACASX.Structured.Model
import CPSLib.Examples.ACASX.Lemmas
import CPSLib.Stdlib.ModelFacts

/-!
# ACASX (STTT17): proofs of the claims of the hybrid models

This file imports the hybrid models and the shared lemmas (`CPSLib.Examples.ACASX.Lemmas`), not
`Challenge.lean`. Each model's flow is solved in closed form (`flightAt`). The scalar
preservation lemmas then carry the safe region from the start of a flow to every later point.

- Safety (`TriggeredModel.Safety`): the invariant is the model's region for the displayed
  advisory. A new advisory enters it through the controller's test, and a kept one stays in it
  along the flow:
  - Models 1 and 3: `loSafeFor_flightAt`, `safeFor_flightAt`;
  - Model 2: `delayedSafeFor_flightAt`, which splits at the end of the delay;
  - Models 4 and 5: `safeForWithin_flightAt`, `safeableFor_flightAt`, which also keep the clock
    within the horizon.
- Continuation (Models 1 to 3 and 5): every decision can start its flow, and a run gains time:
  - Models 1 and 2: from every configuration, the pilot accelerates in the advisory's direction
    by `alo` (Model 2: `max alo (-ad)`), which follows the advisory forever;
  - Model 3: from every configuration, the pilot accelerates towards the lower target and holds
    there (`belowLower`);
  - Model 5: from every configuration in its region (`timeLockFree_of_invariant`). Before the end of
    the horizon the pilot follows the advisory to its end (`horizonRank`). At the end ACAS X
    displays the escape, which is safe forever there (`escape_at_end`) and safeable because its
    own strengthening is at least as fast (`escapeAdvisory_safeable`), and the pilot follows it
    for a whole horizon (`safeable_gain`).
- Model 4 is claimed safe only.

The sanity claims (`CanReach`, `ControllerNeeded`) are proved in `Sanity/Proof.lean`.
-/

noncomputable section

open CPSLib

namespace ACASX.Structured

/-! ## Specifications -/

/-- No near mid-air collision: the intruder is horizontally farther than `rp` or vertically
farther than `hp` from the ownship. -/
def NoNMAC (rp hp : ℝ) : Encounter → Prop
  | { r, h, .. } => rp < |r| ∨ hp < |h|

/-- Model 2's region: `advisory` is safe once the remaining response delay has run out. -/
def DelayedRegion (rp hp rv alo ad : ℝ) (advisory : Advisory) : DelayedEncounter → Prop
  | ⟨encounter, delay⟩ => advisory.DelayedSafeFor encounter rp hp rv alo ad delay

/-- Model 2's postcondition: no NMAC, and the encounter is in Model 2's region. -/
def DelayedSafe (rp hp rv alo ad : ℝ) (advisory : Advisory) : DelayedEncounter → Prop
  | ⟨encounter, delay⟩ =>
    NoNMAC rp hp encounter ∧ advisory.DelayedSafeFor encounter rp hp rv alo ad delay

/-- Model 4's region: the clock is within the horizon, and `advisory` is safe for the rest of
it. -/
def BoundedRegion (rp hp rv alo aup : ℝ) (limit : TimeHorizon) (advisory : ConsistentAdvisory) :
    ClockedEncounter → Prop
  | ⟨encounter, clock⟩ =>
    limit.includes 0 clock ∧ advisory.SafeForWithin encounter rp hp rv alo aup limit clock

/-- Model 4's postcondition: no NMAC, and the encounter is in Model 4's region. -/
def BoundedSafe (rp hp rv alo aup : ℝ) (limit : TimeHorizon) (advisory : ConsistentAdvisory) :
    ClockedEncounter → Prop
  | ⟨encounter, clock⟩ =>
    NoNMAC rp hp encounter ∧ limit.includes 0 clock ∧
      advisory.SafeForWithin encounter rp hp rv alo aup limit clock

/-- Model 5's region: the clock is within the horizon, and `advisory` is safeable for the rest
of it at the escape speeds `escape`. -/
def SafeableRegion (rp hp rv alo aup : ℝ) (duration : Duration) (escape : EscapeSpeeds)
    (advisory : ConsistentAdvisory) : ClockedEncounter → Prop
  | ⟨encounter, clock⟩ =>
    clock ≤ duration.val ∧
      advisory.SafeableWith encounter rp hp rv alo aup duration clock escape

/-- Model 5's postcondition: no NMAC, and the encounter is in Model 5's region. -/
def SafeableSafe (rp hp rv alo aup : ℝ) (duration : Duration) (escape : EscapeSpeeds)
    (advisory : ConsistentAdvisory) : ClockedEncounter → Prop
  | ⟨encounter, clock⟩ =>
    NoNMAC rp hp encounter ∧ clock ≤ duration.val ∧
      advisory.SafeableWith encounter rp hp rv alo aup duration clock escape

/-! ## Flights -/

/-- The encounter `t` after `encounter` under the vertical acceleration `a`. -/
def flightAt (rv a : ℝ) (encounter : Encounter) (t : ℝ) : Encounter :=
  ⟨encounter.r - rv * t, encounter.h - (a / 2 * t ^ 2 + encounter.v * t), encounter.v + a * t⟩

/-- Every flight is the closed-form one. -/
theorem flight_solution (rv a : ℝ) (domain : Encounter → Prop) (encounter : Encounter)
    (path : ℝ → Encounter) (T : ℝ)
    (hEvol : IsEvolution path (Evolvable.denotation (flight rv a)) domain encounter T) :
    ∀ t ∈ Set.Icc 0 T, path t = flightAt rv a encounter t := by
  intro t ht
  have h := Scalar.motion_solution rv a encounter.r encounter.h encounter.v T (fun _ => True)
    (fun τ => ODEState.toFields (path τ))
    ⟨congrArg ODEState.toFields hEvol.1, fun _ _ => trivial, hEvol.2.2⟩ t ht
  rw [← ODEState.ofFields_toFields (path t), h]
  rfl

/-- The closed-form flight is a flight. -/
theorem flight_isEvolution (rv a : ℝ) (domain : Encounter → Prop) (encounter : Encounter)
    (T : ℝ) (hDomain : ∀ t ∈ Set.Icc 0 T, domain (flightAt rv a encounter t)) :
    IsEvolution (flightAt rv a encounter) (Evolvable.denotation (flight rv a)) domain
      encounter T := by
  refine ⟨by simp [flightAt], hDomain, fun t _ => ?_⟩
  change HasDerivWithinAt (fun τ => (encounter.r - rv * τ,
      encounter.h - (a / 2 * τ ^ 2 + encounter.v * τ), encounter.v + a * τ))
    (-rv, -(encounter.v + a * t), a) (Set.Icc 0 T) t
  have hr := ((hasDerivAt_id t).const_mul rv).const_sub encounter.r
  have hh := ((((hasDerivAt_id t).pow 2).const_mul (a / 2)).add
    ((hasDerivAt_id t).const_mul encounter.v)).const_sub encounter.h
  have hv := ((hasDerivAt_id t).const_mul a).const_add encounter.v
  convert (hr.prodMk (hh.prodMk hv)).hasDerivWithinAt using 1
  · rfl
  · simp only [id, Prod.mk.injEq]
    refine ⟨by ring, by push_cast; ring, by ring⟩

/-- A flow with the time since the decision: a path of the plant along which the clock is the
time. -/
theorem mem_evolve_clocked {D S : Type} [Evolvable D S] (ode : D) (dom : S × ℝ → Prop)
    {s s' : S} {d : ℝ} (h : (s', d) ∈ SetM.run (evolve (ode, timeODE) dom (s, 0))) :
    ∃ path : ℝ → S, 0 ≤ d ∧ path 0 = s ∧ Evolvable.denotation ode path (Set.Icc 0 d) ∧
      (∀ t ∈ Set.Icc 0 d, dom (path t, t)) ∧ path d = s' := by
  obtain ⟨T, hT, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp h
  have hClock : ∀ t ∈ Set.Icc 0 T, (traj t).2 = t := fun t ht =>
    Scalar.trajectory_eq T (fun t => (traj t).2) id (fun _ => 1)
      (fun t ht => hEvol.2.2.2 t ht) (fun t _ => (hasDerivAt_id t).hasDerivWithinAt)
      (by simp [hEvol.1]) ht
  obtain rfl : d = T := by
    have hEnd₂ := congrArg Prod.snd hEnd
    rw [hClock T ⟨hT, le_rfl⟩] at hEnd₂
    exact hEnd₂.symm
  refine ⟨fun t => (traj t).1, hT, congrArg Prod.fst hEvol.1, hEvol.2.2.1, fun t ht => ?_,
    congrArg Prod.fst hEnd⟩
  convert hEvol.2.1 t ht using 1
  exact Prod.ext rfl (hClock t ht).symm

/-! ## Model 1: Immediate Response -/

theorem mem_immediateController {rp hp rv alo : ℝ} {advisory : Advisory}
    {encounter : Encounter} {c : Command Advisory} :
    c ∈ SetM.run (immediateController rp hp rv alo advisory encounter) ↔
      (c.advisory = advisory ∨ c.advisory.LoSafeFor encounter rp hp rv alo) ∧
        c.advisory.IsSatisfiedLo encounter.v c.a alo := by
  obtain ⟨adv, a⟩ := c
  simp only [immediateController, bind_pure_comp, map_eq_bind_pure_comp, abort_bind,
    mem_run_bind, mem_run_choose, mem_run_ite, mem_run_ensure, mem_run_pure, Command.mk.injEq,
    not_or, not_le, mem_run_abort, and_false, or_false, true_and, exists_eq_right_right',
    exists_const, Bool.not_eq_true, Bool.exists_bool, Bool.false_eq_true, false_and, false_or,
    Bool.true_eq_false]
  constructor
  · rintro (⟨hs, rfl⟩ | ⟨h, hs⟩)
    · exact ⟨Or.inl rfl, hs⟩
    · exact ⟨Or.inr h, hs⟩
  · rintro ⟨rfl | h, hs⟩
    · exact Or.inl ⟨hs, rfl⟩
    · exact Or.inr ⟨h, hs⟩

theorem sign_mul_sign_mul (direction : Direction) (x : ℝ) :
    direction.sign * (direction.sign * x) = x := by
  cases direction <;> simp [Direction.sign]

/-- Following an advisory keeps its lower safe region. -/
theorem loSafeFor_flightAt {rp hp rv alo : ℝ} (halo : 0 < alo) {advisory : Advisory}
    {encounter : Encounter} {a T : ℝ} (hT : 0 ≤ T)
    (hStart : advisory.IsSatisfiedLo encounter.v a alo)
    (hFinish : advisory.IsSatisfiedLo (encounter.v + a * T) a alo)
    (hSafe : advisory.LoSafeFor encounter rp hp rv alo) :
    advisory.LoSafeFor (flightAt rv a encounter T) rp hp rv alo := by
  rw [Representation.loSafeFor_iff] at hSafe ⊢
  exact Scalar.lower_kinematic_preserved rp hp rv alo _ _ _ _ _ a T halo
    (Representation.direction_valid _) hT hStart hFinish hSafe

/-- The safety argument of Model 1: the displayed advisory stays safe if followed forever. -/
theorem immediate_safety (rp hp rv alo : ℝ) (hBounds : Bounds rp hp rv alo) :
    (immediateModel rp hp rv alo).Safety
      (fun _ c encounter => c.advisory.LoSafeFor encounter rp hp rv alo) := by
  refine { controller := ?_ }
  intro k c s t hs c' hc'
  have hc := mem_immediateController.mp hc'
  have hInit : c'.advisory.LoSafeFor s rp hp rv alo := by
    rcases hc.1 with h | h
    · rw [h]
      exact hs
    · exact h
  rintro ⟨⟩ ⟨s₀, d₀⟩ ⟨rfl, rfl⟩ ⟨s', d'⟩ hs'
  obtain ⟨path, hd, h0, hODE, hDom, rfl⟩ := mem_evolve_clocked _ _ hs'
  have hSol := flight_solution rv c'.a (fun _ => True) _ path d' ⟨h0, fun _ _ => trivial, hODE⟩
  have hFinish := (hDom d' ⟨hd, le_rfl⟩).1
  rw [hSol d' ⟨hd, le_rfl⟩] at hFinish ⊢
  exact loSafeFor_flightAt hBounds.2.2.2 hd hc.2 hFinish hInit

theorem immediate_safe (rp hp rv alo : ℝ) (hBounds : Bounds rp hp rv alo) :
    ∀ x : Config Unit (Command Advisory) Encounter,
      x.command.advisory.LoSafeFor x.state rp hp rv alo →
        ∀ y ∈ SetM.run ((immediateModel rp hp rv alo).program x),
          NoNMAC rp hp y.state ∧ y.command.advisory.LoSafeFor y.state rp hp rv alo := by
  intro x hx y hy
  have hSafe := (immediate_safety rp hp rv alo hBounds).ensures x hx y hy
  refine ⟨?_, hSafe⟩
  obtain ⟨_, _, ⟨r, h, v⟩, _⟩ := y
  rw [Representation.loSafeFor_iff] at hSafe
  exact Scalar.lower_implies_noNMAC rp hp rv alo r h v _ _ hBounds.2.2.2
    (Representation.direction_valid _) hSafe

/-- From every configuration a run gains one unit of time: ACAS X keeps the advisory, and the
pilot accelerates towards its target by `alo`, which follows it forever. -/
theorem immediate_gain (rp hp rv alo : ℝ) :
    ∀ x : Config Unit (Command Advisory) Encounter,
      (flightPlant Advisory rv).domain x.context x.state →
        ∃ y ∈ SetM.run ((immediateModel rp hp rv alo).program x), x.time + 1 ≤ y.time := by
  rintro ⟨k, c, s, t⟩ _
  let c' : Command Advisory :=
    { advisory := c.advisory, a := c.advisory.direction.sign * alo }
  have hFollow : ∀ v, c'.advisory.IsSatisfiedLo v c'.a alo :=
    fun _ => Or.inr (sign_mul_sign_mul _ _).ge
  have hStep := (immediateModel rp hp rv alo).mem_step_of_evolution ⟨k, c, s, t⟩ (c := c')
    (Set.mem_singleton _) (mem_immediateController.mpr ⟨Or.inl rfl, hFollow _⟩) zero_le_one ()
    (flight_isEvolution rv c'.a _ s 1 fun _ _ => trivial) (fun _ _ => hFollow _)
  exact ⟨_, (immediateModel rp hp rv alo).mem_program_step
    ((immediateModel rp hp rv alo).mem_program_self _) hStep, le_rfl⟩

theorem immediate_timeLockFree (rp hp rv alo : ℝ) :
    ∀ x : Config Unit (Command Advisory) Encounter,
      ∀ y ∈ SetM.run ((immediateModel rp hp rv alo).program x),
        (immediateModel rp hp rv alo).TimeLockFree y := by
  intro x y _
  refine (immediateModel rp hp rv alo).timeLockFree_of_uniform one_pos
    (immediate_gain rp hp rv alo) ?_
  refine (immediateModel rp hp rv alo).ready_of_no_interrupt rfl fun k _ c hc => ?_
  rw [TriggeredModel.flow_nonempty_iff]
  obtain ⟨_, _, ⟨r, h, v⟩, _⟩ := y
  exact ⟨⟨(), (mem_immediateController.mp hc).2⟩, trivial⟩

/-! ## Model 3: Two-Sided Advisories -/

theorem sign_mul_self (direction : Direction) : direction.sign * direction.sign = 1 := by
  cases direction <;> simp [Direction.sign]

theorem mem_twoSidedController {rp hp rv alo aup : ℝ} {advisory : ConsistentAdvisory}
    {encounter : Encounter} {c : Command ConsistentAdvisory} :
    c ∈ SetM.run (twoSidedController rp hp rv alo aup advisory encounter) ↔
      (c.advisory = advisory ∨ c.advisory.SafeFor encounter rp hp rv alo aup) ∧
        c.advisory.IsSatisfied encounter.v c.a alo aup := by
  obtain ⟨adv, a⟩ := c
  simp only [twoSidedController, bind_pure_comp, map_eq_bind_pure_comp, abort_bind,
    mem_run_bind, mem_run_choose, mem_run_ite, mem_run_ensure, mem_run_pure, Command.mk.injEq,
    mem_run_abort, and_false, or_false, true_and, exists_eq_right_right', exists_const,
    Bool.exists_bool, Bool.false_eq_true, false_and, false_or, not_false_eq_true,
    not_true_eq_false]
  constructor
  · rintro (⟨hs, rfl⟩ | ⟨h, hs⟩)
    · exact ⟨Or.inl rfl, hs⟩
    · exact ⟨Or.inr h, hs⟩
  · rintro ⟨rfl | h, hs⟩
    · exact Or.inl ⟨hs, rfl⟩
    · exact Or.inr ⟨h, hs⟩

/-- Following a two-sided advisory keeps its safe region. -/
theorem safeFor_flightAt {rp hp rv alo aup : ℝ} (halo : 0 < alo) (haup : 0 < aup)
    {advisory : TwoSidedAdvisory} {encounter : Encounter} {a T : ℝ} (hT : 0 ≤ T)
    (hStart : advisory.lowerAdvisory.IsSatisfiedLo encounter.v a alo ∧
      advisory.upperAdvisory.IsSatisfiedUp encounter.v a aup)
    (hFinish : advisory.lowerAdvisory.IsSatisfiedLo (encounter.v + a * T) a alo ∧
      advisory.upperAdvisory.IsSatisfiedUp (encounter.v + a * T) a aup)
    (hSafe : advisory.SafeFor encounter rp hp rv alo aup) :
    advisory.SafeFor (flightAt rv a encounter T) rp hp rv alo aup := by
  rcases hSafe with hLo | hUp
  · exact Or.inl (loSafeFor_flightAt halo hT hStart.1 hFinish.1 hLo)
  · right
    rw [Representation.upSafeFor_iff] at hUp ⊢
    exact Scalar.upper_kinematic_preserved rp hp rv aup _ _ _ _ _ a T haup
      (Representation.direction_valid _) hT hStart.2 hFinish.2 hUp

/-- A two-sided safe region has no NMAC. -/
theorem noNMAC_of_safeFor {rp hp rv alo aup : ℝ} (halo : 0 < alo) (haup : 0 < aup)
    {advisory : TwoSidedAdvisory} {encounter : Encounter}
    (hSafe : advisory.SafeFor encounter rp hp rv alo aup) : NoNMAC rp hp encounter := by
  obtain ⟨r, h, v⟩ := encounter
  rcases hSafe with hLo | hUp
  · rw [Representation.loSafeFor_iff] at hLo
    exact Scalar.lower_implies_noNMAC rp hp rv alo r h v _ _ halo
      (Representation.direction_valid _) hLo
  · rw [Representation.upSafeFor_iff] at hUp
    exact Scalar.upper_implies_noNMAC rp hp rv aup r h v _ _ haup
      (Representation.direction_valid _) hUp

/-- The safety argument of Model 3: the displayed advisory stays safe if followed forever. -/
theorem twoSided_safety (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (hBounds : Bounds rp hp rv alo) :
    (twoSidedModel rp hp rv alo aup haup).Safety
      (fun _ c encounter => c.advisory.SafeFor encounter rp hp rv alo aup) := by
  refine { controller := ?_ }
  intro k c s t hs c' hc'
  have hc := mem_twoSidedController.mp hc'
  have hInit : c'.advisory.SafeFor s rp hp rv alo aup := by
    rcases hc.1 with h | h
    · rw [h]
      exact hs
    · exact h
  rintro ⟨⟩ ⟨s₀, d₀⟩ ⟨rfl, rfl⟩ ⟨s', d'⟩ hs'
  obtain ⟨path, hd, h0, hODE, hDom, rfl⟩ := mem_evolve_clocked _ _ hs'
  have hSol := flight_solution rv c'.a (fun _ => True) _ path d' ⟨h0, fun _ _ => trivial, hODE⟩
  have hFinish := (hDom d' ⟨hd, le_rfl⟩).1
  rw [hSol d' ⟨hd, le_rfl⟩] at hFinish ⊢
  exact safeFor_flightAt hBounds.2.2.2 (hBounds.2.2.2.trans_le haup) hd hc.2 hFinish hInit

theorem twoSided_safe (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (hBounds : Bounds rp hp rv alo) :
    ∀ x : Config Unit (Command ConsistentAdvisory) Encounter,
      x.command.advisory.SafeFor x.state rp hp rv alo aup →
        ∀ y ∈ SetM.run ((twoSidedModel rp hp rv alo aup haup).program x), NoNMAC rp hp y.state :=
  fun x hx y hy => noNMAC_of_safeFor hBounds.2.2.2 (hBounds.2.2.2.trans_le haup)
    ((twoSided_safety rp hp rv alo aup haup hBounds).ensures x hx y hy)

/-- Whether the ownship is short of the lower target of the displayed advisory: then the pilot
accelerates towards it, and the run gains time once it is reached. -/
def belowLower (x : Config Unit (Command ConsistentAdvisory) Encounter) : ℕ :=
  if x.command.advisory.direction.sign * x.command.advisory.lower ≤
      x.command.advisory.direction.sign * x.state.v then 0 else 1

/-- From every configuration a run gains one unit of time. ACAS X keeps the advisory. At or
beyond its lower target the pilot flies `0`, which follows it forever; short of it the pilot
accelerates towards it by `alo` until it is reached. -/
theorem twoSided_gain (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (halo : 0 < alo) :
    ∀ x : Config Unit (Command ConsistentAdvisory) Encounter,
      (flightPlant ConsistentAdvisory rv).domain x.context x.state →
        ∃ y ∈ SetM.run ((twoSidedModel rp hp rv alo aup haup).program x), x.time + 1 ≤ y.time := by
  refine (twoSidedModel rp hp rv alo aup haup).gain_of_rank belowLower ?_
  rintro ⟨k, c, s, t⟩ _
  set w := c.advisory.direction.sign with hw
  by_cases hv : w * c.advisory.lower ≤ w * s.v
  · -- At or beyond the lower target: fly `0`.
    let c' : Command ConsistentAdvisory := { advisory := c.advisory, a := 0 }
    have hFollow : ∀ τ : ℝ, c'.advisory.IsSatisfied (s.v + c'.a * τ) c'.a alo aup :=
      fun τ => ⟨Or.inl (by
        change w * c.advisory.lower ≤ w * (s.v + 0 * τ)
        rw [zero_mul, add_zero]
        exact hv), Or.inr (by
        change w * 0 ≤ 0
        rw [mul_zero])⟩
    have hStep := (twoSidedModel rp hp rv alo aup haup).mem_step_of_evolution ⟨k, c, s, t⟩ (c := c')
      (Set.mem_singleton _) (mem_twoSidedController.mpr ⟨Or.inl rfl, by simpa using hFollow 0⟩)
      zero_le_one () (flight_isEvolution rv c'.a _ s 1 fun _ _ => trivial)
      (fun τ _ => hFollow τ)
    exact ⟨_, hStep, Or.inl le_rfl⟩
  · -- Short of the lower target: accelerate towards it until it is reached.
    push Not at hv
    let c' : Command ConsistentAdvisory := { advisory := c.advisory, a := w * alo }
    let τ := (w * c.advisory.lower - w * s.v) / alo
    have hτ : 0 ≤ τ := div_nonneg (by linarith) halo.le
    have hVel : ∀ σ : ℝ, w * (s.v + c'.a * σ) = w * s.v + alo * σ := fun σ => by
      linear_combination alo * σ * sign_mul_self c.advisory.direction
    have hReach : w * (s.v + c'.a * τ) = w * c.advisory.lower := by
      rw [hVel]
      simp only [τ]
      field_simp
      ring
    have hFollow : ∀ σ ∈ Set.Icc 0 τ,
        c'.advisory.IsSatisfied (s.v + c'.a * σ) c'.a alo aup := by
      intro σ hσ
      have hAcc : w * c'.a = alo := sign_mul_sign_mul _ _
      refine ⟨Or.inr hAcc.ge, Or.inl ⟨?_, hAcc.trans_le haup⟩⟩
      have hστ : alo * σ ≤ alo * τ := mul_le_mul_of_nonneg_left hσ.2 halo.le
      have := c.advisory.consistent
      change w * (s.v + c'.a * σ) ≤ w * c.advisory.upper
      linarith [hVel σ, hVel τ]
    have hStep := (twoSidedModel rp hp rv alo aup haup).mem_step_of_evolution ⟨k, c, s, t⟩ (c := c')
      (Set.mem_singleton _)
      (mem_twoSidedController.mpr ⟨Or.inl rfl, by simpa using hFollow 0 ⟨le_rfl, hτ⟩⟩)
      hτ () (flight_isEvolution rv c'.a _ s τ fun _ _ => trivial) hFollow
    refine ⟨_, hStep, Or.inr ?_⟩
    have hBelow : belowLower ⟨k, c, s, t⟩ = 1 := ite_eq_right (not_le.mpr hv)
    have hAt : belowLower ⟨k, c', flightAt rv c'.a s τ, t + τ⟩ = 0 := ite_eq_left hReach.ge
    rw [hBelow, hAt]
    exact zero_lt_one

theorem twoSided_timeLockFree (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (halo : 0 < alo) :
    ∀ x : Config Unit (Command ConsistentAdvisory) Encounter,
      ∀ y ∈ SetM.run ((twoSidedModel rp hp rv alo aup haup).program x),
        (twoSidedModel rp hp rv alo aup haup).TimeLockFree y := by
  intro x y _
  refine (twoSidedModel rp hp rv alo aup haup).timeLockFree_of_uniform one_pos
    (twoSided_gain rp hp rv alo aup haup halo) ?_
  refine (twoSidedModel rp hp rv alo aup haup).ready_of_no_interrupt rfl fun k _ c hc => ?_
  rw [TriggeredModel.flow_nonempty_iff]
  obtain ⟨_, _, ⟨r, h, v⟩, _⟩ := y
  exact ⟨⟨(), (mem_twoSidedController.mp hc).2⟩, trivial⟩

/-! ## Models 4 and 5: the clocked flight -/

/-- A flight with the advisory's clock is the closed-form one. -/
theorem clockedFlight_solution (rv a : ℝ) (domain : ClockedEncounter → Prop)
    (encounter : Encounter) (clock : ℝ) (path : ℝ → ClockedEncounter) (T : ℝ)
    (hEvol : IsEvolution path (Evolvable.denotation (clockedFlight rv a)) domain
      ⟨encounter, clock⟩ T) :
    ∀ t ∈ Set.Icc 0 T, path t = ⟨flightAt rv a encounter t, clock + t⟩ := by
  intro t ht
  have hFlight : IsEvolution (fun τ => (path τ).toEncounter) (Evolvable.denotation (flight rv a))
      (fun _ => True) encounter T := by
    refine ⟨congrArg ClockedEncounter.toEncounter hEvol.1, fun _ _ => trivial, fun τ hτ => ?_⟩
    have h := hEvol.2.2 τ hτ
    exact h.fst.prodMk (h.snd.fst.prodMk h.snd.snd.fst)
  have hClock : (path t).clock = clock + t :=
    Scalar.trajectory_eq T (fun t => (path t).clock) (fun t => clock + t)
      (fun _ => 1) (fun t ht => (hEvol.2.2 t ht).snd.snd.snd)
      (fun t _ => ((hasDerivAt_id t).const_add clock).hasDerivWithinAt)
      (by simp [hEvol.1]) ht
  calc path t = ⟨(path t).toEncounter, (path t).clock⟩ := rfl
    _ = _ := by rw [flight_solution rv a _ encounter _ T hFlight t ht, hClock]

/-- The closed-form flight with the advisory's clock is a flight. -/
theorem clockedFlight_isEvolution (rv a : ℝ) (domain : ClockedEncounter → Prop)
    (encounter : Encounter) (clock T : ℝ)
    (hDomain : ∀ t ∈ Set.Icc 0 T, domain ⟨flightAt rv a encounter t, clock + t⟩) :
    IsEvolution (fun t => ⟨flightAt rv a encounter t, clock + t⟩)
      (Evolvable.denotation (clockedFlight rv a)) domain ⟨encounter, clock⟩ T := by
  refine ⟨by simp [flightAt], hDomain, fun t ht => ?_⟩
  have h := (flight_isEvolution rv a (fun _ => True) encounter T fun _ _ => trivial).2.2 t ht
  exact h.fst.prodMk (h.snd.fst.prodMk
    (h.snd.snd.prodMk ((hasDerivAt_id t).const_add clock).hasDerivWithinAt))

theorem mem_clockedController {alo aup : ℝ} {Safe : Encounter → TwoSidedAdvisory → Prop}
    {advisory : ConsistentAdvisory} {encounter : Encounter} {t : ℝ} {c : ClockedCommand} :
    c ∈ SetM.run (clockedController alo aup Safe advisory encounter t) ↔
      ((c.advisory = advisory ∧ c.clock = t) ∨
        (Safe encounter c.advisory.toTwoSidedAdvisory ∧ c.clock = 0)) ∧
        c.advisory.IsSatisfied encounter.v c.a alo aup := by
  obtain ⟨⟨adv, a⟩, clock⟩ := c
  simp only [clockedController, bind_pure_comp, map_eq_bind_pure_comp, abort_bind,
    mem_run_bind, mem_run_choose, mem_run_ite, mem_run_ensure, mem_run_pure,
    mem_run_abort, and_false, or_false, true_and, exists_const, Bool.exists_bool,
    Bool.false_eq_true, false_and, false_or, not_false_eq_true, not_true_eq_false,
    ClockedCommand.mk.injEq, Command.mk.injEq]
  constructor
  · rintro (⟨x, hs, ⟨rfl, rfl⟩, rfl⟩ | ⟨x, hS, y, hs, ⟨rfl, rfl⟩, rfl⟩)
    · exact ⟨Or.inl ⟨rfl, rfl⟩, hs⟩
    · exact ⟨Or.inr ⟨hS, rfl⟩, hs⟩
  · rintro ⟨⟨rfl, rfl⟩ | ⟨hS, rfl⟩, hs⟩
    · exact Or.inl ⟨a, hs, ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨adv, hS, a, hs, ⟨rfl, rfl⟩, rfl⟩

/-- The clock of a flow within the horizon, as the scalar lemmas state it. -/
theorem le_horizon_of_includes {limit : TimeHorizon} {clock : ℝ}
    (h : limit.includes 0 clock) :
    clock ≤ Representation.horizonValue limit ∨ Representation.horizonValue limit < 0 := by
  rw [Representation.includes_iff, sub_zero] at h
  exact h

/-- A new advisory's clock `0` is within every horizon. -/
theorem includes_zero (limit : TimeHorizon) : limit.includes 0 0 := by
  cases limit with
  | unlimited => trivial
  | bounded duration =>
    change (0 : ℝ) ≤ duration.val - 0
    rw [sub_zero]
    exact duration.2

/-! ## Model 4: Bounded-Time Safety -/

/-- Following a two-sided advisory keeps its safe region for the rest of the horizon. -/
theorem safeForWithin_flightAt {rp hp rv alo aup : ℝ} (halo : 0 < alo) (haup : 0 < aup)
    {advisory : TwoSidedAdvisory} {encounter : Encounter} {limit : TimeHorizon}
    {clock a T : ℝ} (hT : 0 ≤ T)
    (hStart : advisory.lowerAdvisory.IsSatisfiedLo encounter.v a alo ∧
      advisory.upperAdvisory.IsSatisfiedUp encounter.v a aup)
    (hFinish : advisory.lowerAdvisory.IsSatisfiedLo (encounter.v + a * T) a alo ∧
      advisory.upperAdvisory.IsSatisfiedUp (encounter.v + a * T) a aup)
    (hSafe : advisory.SafeForWithin encounter rp hp rv alo aup limit clock) :
    advisory.SafeForWithin (flightAt rv a encounter T) rp hp rv alo aup limit (clock + T) := by
  rw [Representation.safeForWithin_iff] at hSafe ⊢
  rcases hSafe with hLo | hUp
  · exact Or.inl (Scalar.lower_bounded_preserved rp hp rv alo _ clock _ _ _ _ _ a T halo
      (Representation.direction_valid _) hT hStart.1 hFinish.1 hLo)
  · exact Or.inr (Scalar.upper_bounded_preserved rp hp rv aup _ clock _ _ _ _ _ a T haup
      (Representation.direction_valid _) hT hStart.2 hFinish.2 hUp)

/-- The safety argument of Model 4: the clock stays within the horizon, and the displayed
advisory stays safe for the rest of it. -/
theorem bounded_safety (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (limit : TimeHorizon)
    (hBounds : Bounds rp hp rv alo) :
    (boundedModel rp hp rv alo aup haup limit).Safety
      (fun _ c s => BoundedRegion rp hp rv alo aup limit c.advisory s) := by
  refine { controller := ?_ }
  rintro k c ⟨s, clock⟩ t hs c' hc'
  have hc := (mem_clockedController (Safe := fun encounter advisory =>
    advisory.SafeForWithin encounter rp hp rv alo aup limit 0)).mp hc'
  have hInit : BoundedRegion rp hp rv alo aup limit c'.advisory ⟨s, c'.clock⟩ := by
    rcases hc.1 with ⟨h, hClock⟩ | ⟨h, hClock⟩
    · rw [h, hClock]
      exact hs
    · rw [hClock]
      exact ⟨includes_zero limit, h⟩
  rintro ⟨⟩ ⟨s₀, d₀⟩ ⟨rfl, rfl⟩ ⟨⟨s', clock'⟩, d'⟩ hs'
  obtain ⟨path, hd, h0, hODE, hDom, hEnd⟩ := mem_evolve_clocked _ _ hs'
  have hSol := clockedFlight_solution rv c'.a (fun _ => True) s c'.clock path d'
    ⟨h0, fun _ _ => trivial, hODE⟩ d' ⟨hd, le_rfl⟩
  have hFinish := (hDom d' ⟨hd, le_rfl⟩).1
  rw [hSol] at hFinish hEnd
  obtain ⟨rfl, rfl⟩ := ClockedEncounter.mk.inj hEnd
  have hEndDomain : limit.includes 0 (c'.clock + d') ∧
      c'.advisory.IsSatisfied (s.v + c'.a * d') c'.a alo aup := hFinish
  exact ⟨hEndDomain.1, safeForWithin_flightAt (encounter := s) (a := c'.a) hBounds.2.2.2
    (hBounds.2.2.2.trans_le haup) hd hc.2 hEndDomain.2 hInit.2⟩

theorem bounded_safe (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (limit : TimeHorizon)
    (hBounds : Bounds rp hp rv alo) :
    ∀ x, BoundedRegion rp hp rv alo aup limit x.command.advisory x.state →
      ∀ y ∈ SetM.run ((boundedModel rp hp rv alo aup haup limit).program x),
        BoundedSafe rp hp rv alo aup limit y.command.advisory y.state := by
  intro x hx y hy
  have hRegion := (bounded_safety rp hp rv alo aup haup limit hBounds).ensures x hx y hy
  obtain ⟨_, _, ⟨⟨r, h, v⟩, clock⟩, _⟩ := y
  obtain ⟨hClock, hSafe⟩ := hRegion
  refine ⟨?_, hClock, hSafe⟩
  rw [Representation.safeForWithin_iff] at hSafe
  exact Scalar.bounded_region_noNMAC rp hp rv alo aup _ clock r h v _ _ _ hBounds.2.2.2
    (hBounds.2.2.2.trans_le haup) (Representation.direction_valid _)
    (le_horizon_of_includes hClock) hSafe

/-! ## Model 5: Safeability -/

/-- Following a two-sided advisory within its horizon keeps it safeable. -/
theorem safeableFor_flightAt {rp hp rv alo aup : ℝ} (halo : 0 < alo) (haup : 0 < aup)
    {advisory : TwoSidedAdvisory} {encounter : Encounter} {duration : Duration}
    {vloEx vupEx clock a T : ℝ} (hT : 0 ≤ T) (hHorizon : clock + T ≤ duration.val)
    (hStart : advisory.lowerAdvisory.IsSatisfiedLo encounter.v a alo ∧
      advisory.upperAdvisory.IsSatisfiedUp encounter.v a aup)
    (hFinish : advisory.lowerAdvisory.IsSatisfiedLo (encounter.v + a * T) a alo ∧
      advisory.upperAdvisory.IsSatisfiedUp (encounter.v + a * T) a aup)
    (hSafe : advisory.SafeableFor encounter rp hp rv alo aup duration clock vloEx vupEx) :
    advisory.SafeableFor (flightAt rv a encounter T) rp hp rv alo aup duration (clock + T)
      vloEx vupEx := by
  rw [Representation.safeableFor_iff] at hSafe ⊢
  exact Scalar.safeable_kinematic_preserved rp hp rv alo aup _ clock vloEx vupEx _ _ _ _ _ _ a T
    halo haup (Representation.direction_valid _) hT hHorizon hStart hFinish hSafe

/-- The safety argument of Model 5: the clock stays within the horizon, and the displayed
advisory stays safeable. -/
theorem safeable_safety (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (duration : Duration)
    (escape : EscapeSpeeds) (hBounds : Bounds rp hp rv alo) :
    (safeableModel rp hp rv alo aup haup duration escape).Safety
      (fun _ c s => SafeableRegion rp hp rv alo aup duration escape c.advisory s) := by
  refine { controller := ?_ }
  rintro k c ⟨s, clock⟩ t hs c' hc'
  have hc := (mem_clockedController (Safe := fun encounter advisory =>
    advisory.SafeableWith encounter rp hp rv alo aup duration 0 escape)).mp hc'
  have hInit : SafeableRegion rp hp rv alo aup duration escape c'.advisory
      ⟨s, c'.clock⟩ := by
    rcases hc.1 with ⟨h, hClock⟩ | ⟨h, hClock⟩
    · rw [h, hClock]
      exact hs
    · rw [hClock]
      exact ⟨duration.2, h⟩
  rintro ⟨⟩ ⟨s₀, d₀⟩ ⟨rfl, rfl⟩ ⟨⟨s', clock'⟩, d'⟩ hs'
  obtain ⟨path, hd, h0, hODE, hDom, hEnd⟩ := mem_evolve_clocked _ _ hs'
  have hSol := clockedFlight_solution rv c'.a (fun _ => True) s c'.clock path d'
    ⟨h0, fun _ _ => trivial, hODE⟩ d' ⟨hd, le_rfl⟩
  have hFinish := (hDom d' ⟨hd, le_rfl⟩).1
  rw [hSol] at hFinish hEnd
  obtain ⟨rfl, rfl⟩ := ClockedEncounter.mk.inj hEnd
  have hEndDomain : c'.clock + d' ≤ duration.val - 0 ∧
      c'.advisory.IsSatisfied (s.v + c'.a * d') c'.a alo aup := hFinish
  have hHorizon : c'.clock + d' ≤ duration.val := by linarith [hEndDomain.1]
  exact ⟨hHorizon, safeableFor_flightAt (encounter := s) (a := c'.a) hBounds.2.2.2
    (hBounds.2.2.2.trans_le haup) hd hHorizon hc.2 hEndDomain.2 hInit.2⟩

theorem safeable_safe (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (duration : Duration)
    (escape : EscapeSpeeds) (hBounds : Bounds rp hp rv alo) :
    ∀ x, SafeableRegion rp hp rv alo aup duration escape x.command.advisory x.state →
      ∀ y ∈ SetM.run ((safeableModel rp hp rv alo aup haup duration escape).program x),
        SafeableSafe rp hp rv alo aup duration escape y.command.advisory y.state := by
  intro x hx y hy
  have hRegion :=
    (safeable_safety rp hp rv alo aup haup duration escape hBounds).ensures x hx y hy
  obtain ⟨_, ⟨⟨_, _, _⟩, _⟩, ⟨⟨r, h, v⟩, clock⟩, _⟩ := y
  obtain ⟨hClock, hSafe⟩ := hRegion
  refine ⟨?_, hClock, hSafe⟩
  rw [TwoSidedAdvisory.SafeableWith, Representation.safeableFor_iff] at hSafe
  exact Scalar.safeable_region_noNMAC rp hp rv alo aup _ clock _ _ r h v _ _ _
    hBounds.2.2.2 (hBounds.2.2.2.trans_le haup) (Representation.direction_valid _)
    (Or.inl hClock) hSafe

/-! ### Model 5: continuation

At the end of a horizon the escape is safe forever (`escape_at_end`). ACAS X displays it as a new
advisory (`escapeAdvisory`), which is safeable: its own strengthening flies at least as fast, so
it is safe from where following the escape for a horizon ends (`escapeAdvisory_safeable`). The
pilot then follows it for a whole horizon. Before the end of a horizon the pilot follows the
displayed advisory until the end: towards its lower target, then holding (`horizonRank`). -/

/-- An advisory safe forever is safe for every horizon. -/
theorem loSafeForWithin_of_loSafeFor {rp hp rv alo : ℝ} {advisory : Advisory}
    {encounter : Encounter} (limit : TimeHorizon) (t : ℝ)
    (h : advisory.LoSafeFor encounter rp hp rv alo) :
    advisory.LoSafeForWithin encounter rp hp rv alo limit t :=
  fun tn hn hA => h tn hn hA.2

/-- At the end of its horizon, the escape of a safeable advisory is safe forever from the
current encounter. It flies in some direction at a speed no faster than a strengthening. -/
theorem escape_at_end {rp hp rv alo aup : ℝ} (halo : 0 < alo) (haup : 0 < aup)
    {advisory : TwoSidedAdvisory} {encounter : Encounter} {duration : Duration}
    {escape : EscapeSpeeds} (hEscape : escape.reverse ≤ escape.strengthen)
    (hSafe : advisory.SafeableWith encounter rp hp rv alo aup duration duration.val escape) :
    ∃ (direction : Direction) (speed : ℝ), speed ≤ escape.strengthen ∧
      ({ direction, targetv := direction.sign * speed } : Advisory).LoSafeFor
        encounter rp hp rv alo := by
  obtain ⟨direction, lower, upper⟩ := advisory
  rw [TwoSidedAdvisory.SafeableWith, Representation.safeableFor_iff, Scalar.CimplSafeable,
    sub_self] at hSafe
  rcases hSafe with ⟨-, hLower⟩ | ⟨-, hUpper⟩
  · refine ⟨direction, escape.strengthen, le_rfl, ?_⟩
    rw [Representation.loSafeFor_iff]
    exact Scalar.lowerEscape_at_end rp hp rv alo _ _ _ _ lower _ halo
      (Representation.direction_valid _) hLower
  · have hSafe := Scalar.upperEscape_at_end rp hp rv alo aup _ _ _ _ upper _ haup
      (Representation.direction_valid _) hUpper
    cases direction
    · refine ⟨.down, escape.reverse, hEscape, ?_⟩
      rw [Representation.loSafeFor_iff]
      simpa [EscapeSpeeds.reverseTarget, Direction.sign] using hSafe
    · refine ⟨.up, escape.reverse, hEscape, ?_⟩
      rw [Representation.loSafeFor_iff]
      simpa [EscapeSpeeds.reverseTarget, Direction.sign] using hSafe

/-- The escape in `direction` at `speed`, displayed as a new advisory: its lower target is the
escape, and its upper target lies so far beyond that the pilot can accelerate towards the lower
one for a whole horizon. -/
def escapeAdvisory (direction : Direction) (speed alo : ℝ) (duration : Duration)
    (halo : 0 ≤ alo) : ConsistentAdvisory where
  direction := direction
  lower := direction.sign * speed
  upper := direction.sign * (speed + alo * duration.val)
  consistent := by
    rw [sign_mul_sign_mul, sign_mul_sign_mul]
    nlinarith [duration.2]

/-- The displayed escape is safeable: it is safe forever, and its strengthening, at least as
fast, is safe from where following it for a horizon ends. -/
theorem escapeAdvisory_safeable {rp hp rv alo aup : ℝ} (halo : 0 < alo)
    {encounter : Encounter} {duration : Duration} {escape : EscapeSpeeds}
    {direction : Direction} {speed : ℝ} (hSpeed : speed ≤ escape.strengthen)
    (hSafe : ({ direction, targetv := direction.sign * speed } : Advisory).LoSafeFor
      encounter rp hp rv alo) :
    (escapeAdvisory direction speed alo duration halo.le).SafeableWith
      encounter rp hp rv alo aup duration 0 escape := by
  refine Or.inl ⟨loSafeForWithin_of_loSafeFor _ _ hSafe, fun hn vn hEnd => ?_⟩
  rw [Representation.endpointLo_iff] at hEnd
  rw [Representation.loSafeFor_iff] at hSafe ⊢
  exact Scalar.escape_strengthened rp hp rv alo _ _ _ _ _ _ _ _ _ halo
    (Representation.direction_valid _)
    (by
      change direction.sign * (direction.sign * speed) ≤
        direction.sign * (direction.sign * escape.strengthen)
      rw [sign_mul_sign_mul, sign_mul_sign_mul]
      exact hSpeed)
    hEnd hSafe

/-- Progress towards the end of the horizon: `0` at its end, `1` before it at or beyond the lower
target, `2` before it short of the lower target. -/
def horizonRank (duration : Duration) : Config Unit ClockedCommand ClockedEncounter → ℕ
  | ⟨_, { advisory, .. }, ⟨{ v, .. }, clock⟩, _⟩ =>
    if duration.val ≤ clock then 0
    else if advisory.direction.sign * advisory.lower ≤ advisory.direction.sign * v then 1
    else 2

/-- A cycle of Models 4 and 5 from a decision of the controller whose acceleration follows the
advisory within the horizon for `d`. -/
theorem clocked_step {rv alo aup : ℝ} {haup : alo ≤ aup} {limit : TimeHorizon}
    {Safe : Encounter → TwoSidedAdvisory → Prop} (k : Unit) (c : ClockedCommand)
    (s : Encounter) (clock t : ℝ) (c' : ClockedCommand)
    (hc' : c' ∈ SetM.run (clockedController alo aup Safe c.advisory s clock)) {d : ℝ}
    (hd : 0 ≤ d) (hLimit : ∀ τ ∈ Set.Icc 0 d, limit.includes 0 (c'.clock + τ))
    (hFollow : ∀ τ ∈ Set.Icc 0 d, c'.advisory.IsSatisfied (s.v + c'.a * τ) c'.a alo aup) :
    ⟨k, c', ⟨flightAt rv c'.a s d, c'.clock + d⟩, t + d⟩ ∈
      SetM.run ((clockedModel rv alo aup haup limit Safe).step ⟨k, c, ⟨s, clock⟩, t⟩) :=
  (clockedModel rv alo aup haup limit Safe).mem_step_of_evolution ⟨k, c, ⟨s, clock⟩, t⟩
    (Set.mem_singleton _) hc' hd ()
    (clockedFlight_isEvolution rv c'.a _ s c'.clock d fun _ _ => trivial)
    (fun τ hτ => ⟨hLimit τ hτ, hFollow τ hτ⟩)

/-- Within a bounded horizon: the clock stays at most `duration`. -/
theorem includes_of_le {duration : Duration} {clock d : ℝ} (hEnd : clock + d ≤ duration.val) :
    ∀ τ ∈ Set.Icc 0 d, (TimeHorizon.bounded duration).includes 0 (clock + τ) := by
  intro τ hτ
  change clock + τ ≤ duration.val - 0
  linarith [hτ.2]

/-- At or beyond the lower target, the acceleration `0` follows a consistent advisory forever. -/
theorem isSatisfied_zero {alo aup : ℝ} {advisory : ConsistentAdvisory} {v : ℝ}
    (hv : advisory.direction.sign * advisory.lower ≤ advisory.direction.sign * v) (τ : ℝ) :
    advisory.IsSatisfied (v + 0 * τ) 0 alo aup := by
  refine ⟨Or.inl ?_, Or.inr ?_⟩
  · change advisory.direction.sign * advisory.lower ≤ advisory.direction.sign * (v + 0 * τ)
    rw [zero_mul, add_zero]
    exact hv
  · change advisory.direction.sign * 0 ≤ 0
    rw [mul_zero]

/-- Accelerating towards the targets by `alo` follows a consistent advisory as long as the
velocity stays within its upper target. -/
theorem isSatisfied_accelerate {alo aup : ℝ} (haup : alo ≤ aup) {advisory : ConsistentAdvisory}
    {v τ : ℝ}
    (hv : advisory.direction.sign * (v + advisory.direction.sign * alo * τ) ≤
      advisory.direction.sign * advisory.upper) :
    advisory.IsSatisfied (v + advisory.direction.sign * alo * τ)
      (advisory.direction.sign * alo) alo aup := by
  have hAcc : advisory.direction.sign * (advisory.direction.sign * alo) = alo :=
    sign_mul_sign_mul _ _
  exact ⟨Or.inr hAcc.ge, Or.inl ⟨hv, hAcc.trans_le haup⟩⟩

/-- The velocity in the advisory's direction grows by `alo` per unit of time. -/
theorem sign_mul_accelerate (direction : Direction) (v alo τ : ℝ) :
    direction.sign * (v + direction.sign * alo * τ) = direction.sign * v + alo * τ := by
  cases direction <;> simp only [Direction.sign] <;> ring

/-- From every configuration in Model 5's region a cycle gains a whole horizon or gets closer to
the end of the horizon. At its end ACAS X displays the escape, and the pilot follows it for a
horizon. Before it the advisory is kept, and the pilot flies towards its lower target until it is
reached or the horizon ends. -/
theorem safeable_gain (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (duration : Duration)
    (escape : EscapeSpeeds) (hBounds : Bounds rp hp rv alo)
    (hEscape : escape.reverse ≤ escape.strengthen) :
    ∀ x : Config Unit ClockedCommand ClockedEncounter,
      SafeableRegion rp hp rv alo aup duration escape x.command.advisory x.state →
        ∃ y ∈ SetM.run ((safeableModel rp hp rv alo aup haup duration escape).step x),
          x.time + duration.val ≤ y.time ∨ horizonRank duration y < horizonRank duration x := by
  have halo := hBounds.2.2.2
  rintro ⟨k, c, ⟨s, clock⟩, t⟩ ⟨hClock, hSafe⟩
  by_cases hEnd : duration.val ≤ clock
  · -- At the end of the horizon: display the escape and follow it for a horizon.
    have hAt : clock = duration.val := le_antisymm hClock hEnd
    rw [hAt] at hSafe
    obtain ⟨direction, speed, hSpeed, hEsc⟩ :=
      escape_at_end halo (halo.trans_le haup) hEscape hSafe
    have hNew := escapeAdvisory_safeable (aup := aup) (duration := duration) halo hSpeed hEsc
    set advisory := escapeAdvisory direction speed alo duration halo.le with hAdvisory
    by_cases hv : advisory.direction.sign * advisory.lower ≤ advisory.direction.sign * s.v
    · refine ⟨_, clocked_step k c s clock t ⟨⟨advisory, 0⟩, 0⟩
        (mem_clockedController.mpr ⟨Or.inr ⟨hNew, rfl⟩, by simpa using isSatisfied_zero hv 0⟩)
        duration.2 (includes_of_le (by rw [zero_add])) (fun τ _ => isSatisfied_zero hv τ),
        Or.inl le_rfl⟩
    · push Not at hv
      have hFollow : ∀ τ ∈ Set.Icc 0 duration.val,
          advisory.IsSatisfied (s.v + advisory.direction.sign * alo * τ)
            (advisory.direction.sign * alo) alo aup := by
        intro τ hτ
        apply isSatisfied_accelerate haup
        rw [sign_mul_accelerate]
        change direction.sign * s.v < direction.sign * (direction.sign * speed) at hv
        change direction.sign * s.v + alo * τ ≤
          direction.sign * (direction.sign * (speed + alo * duration.val))
        rw [sign_mul_sign_mul] at hv ⊢
        nlinarith [hτ.2]
      refine ⟨_, clocked_step k c s clock t ⟨⟨advisory, advisory.direction.sign * alo⟩, 0⟩
        (mem_clockedController.mpr ⟨Or.inr ⟨hNew, rfl⟩, by
          simpa using hFollow 0 ⟨le_rfl, duration.2⟩⟩)
        duration.2 (includes_of_le (by rw [zero_add])) hFollow, Or.inl le_rfl⟩
  · -- Before the end of the horizon: keep the advisory.
    push Not at hEnd
    have hBefore : horizonRank duration ⟨k, c, ⟨s, clock⟩, t⟩ =
        if c.advisory.direction.sign * c.advisory.lower ≤ c.advisory.direction.sign * s.v
        then 1 else 2 :=
      ite_eq_right (not_le.mpr hEnd)
    by_cases hv : c.advisory.direction.sign * c.advisory.lower ≤ c.advisory.direction.sign * s.v
    · -- At or beyond the lower target: fly `0` until the end of the horizon.
      refine ⟨_, clocked_step k c s clock t ⟨⟨c.advisory, 0⟩, clock⟩
        (mem_clockedController.mpr ⟨Or.inl ⟨rfl, rfl⟩, by simpa using isSatisfied_zero hv 0⟩)
        (sub_nonneg.mpr hEnd.le) (includes_of_le (by rw [add_sub_cancel]))
        (fun τ _ => isSatisfied_zero hv τ), Or.inr ?_⟩
      rw [hBefore, ite_eq_left hv]
      exact Nat.lt_of_le_of_lt (le_of_eq (ite_eq_left (by
        change duration.val ≤ clock + (duration.val - clock)
        rw [add_sub_cancel]))) zero_lt_one
    · -- Short of the lower target: accelerate towards it until it is reached or the horizon
      -- ends.
      push Not at hv
      set w := c.advisory.direction.sign
      set τ := min ((w * c.advisory.lower - w * s.v) / alo) (duration.val - clock) with hτDef
      have hτ : 0 ≤ τ := le_min (div_nonneg (by linarith) halo.le) (by linarith)
      have hτEnd : clock + τ ≤ duration.val := by
        linarith [min_le_right ((w * c.advisory.lower - w * s.v) / alo) (duration.val - clock)]
      have hτGap : alo * τ ≤ w * c.advisory.lower - w * s.v := by
        have := mul_le_mul_of_nonneg_left
          (min_le_left ((w * c.advisory.lower - w * s.v) / alo) (duration.val - clock)) halo.le
        rwa [mul_div_cancel₀ _ halo.ne'] at this
      have hFollow : ∀ σ ∈ Set.Icc 0 τ,
          c.advisory.IsSatisfied (s.v + w * alo * σ) (w * alo) alo aup := by
        intro σ hσ
        apply isSatisfied_accelerate haup
        rw [sign_mul_accelerate]
        have hστ : alo * σ ≤ alo * τ := mul_le_mul_of_nonneg_left hσ.2 halo.le
        linarith [c.advisory.consistent]
      refine ⟨_, clocked_step k c s clock t ⟨⟨c.advisory, w * alo⟩, clock⟩
        (mem_clockedController.mpr ⟨Or.inl ⟨rfl, rfl⟩, by
          simpa using hFollow 0 ⟨le_rfl, hτ⟩⟩)
        hτ (includes_of_le hτEnd) hFollow, Or.inr ?_⟩
      rw [hBefore, ite_eq_right (not_le.mpr hv)]
      change (if duration.val ≤ clock + τ then 0
        else if w * c.advisory.lower ≤ w * (s.v + w * alo * τ) then 1 else 2) < 2
      split_ifs with hAtEnd hReached
      · exact two_pos
      · exact one_lt_two
      · exfalso
        apply hReached
        rw [sign_mul_accelerate]
        rcases min_cases ((w * c.advisory.lower - w * s.v) / alo) (duration.val - clock) with
          ⟨hMin, -⟩ | ⟨hMin, -⟩
        · rw [← hτDef] at hMin
          rw [hMin, mul_div_cancel₀ _ halo.ne']
          linarith
        · rw [← hτDef] at hMin
          exact absurd (by rw [hMin]; ring_nf; rfl) hAtEnd

/-- Every run of Model 5 from its region continues: every decision can start its flow, and
from every configuration in the region a run gains a whole horizon. -/
theorem safeable_timeLockFree (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (duration : Duration)
    (escape : EscapeSpeeds) (hBounds : Bounds rp hp rv alo) (hDuration : 0 < duration.val)
    (hEscape : escape.reverse ≤ escape.strengthen) :
    ∀ x, SafeableRegion rp hp rv alo aup duration escape x.command.advisory x.state →
      ∀ y ∈ SetM.run ((safeableModel rp hp rv alo aup haup duration escape).program x),
        (safeableModel rp hp rv alo aup haup duration escape).TimeLockFree y := by
  intro x hx y hy
  have safety := safeable_safety rp hp rv alo aup haup duration escape hBounds
  have hRegion := safety.ensures x hx y hy
  refine (safeableModel rp hp rv alo aup haup duration escape).timeLockFree_of_invariant
    (fun x => SafeableRegion rp hp rv alo aup duration escape x.command.advisory x.state)
    safety.step hDuration ?_ hRegion ?_
  · exact (safeableModel rp hp rv alo aup haup duration escape).gain_of_rank_within _
      (horizonRank duration) safety.step
      (safeable_gain rp hp rv alo aup haup duration escape hBounds hEscape)
  · refine (safeableModel rp hp rv alo aup haup duration escape).ready_of_no_interrupt rfl
      fun k _ c hc => ?_
    rw [TriggeredModel.flow_nonempty_iff]
    obtain ⟨_, _, ⟨s, clock⟩, _⟩ := y
    obtain ⟨hKind, hFollow⟩ := (mem_clockedController (Safe := fun encounter advisory =>
      advisory.SafeableWith encounter rp hp rv alo aup duration 0 escape)).mp hc
    refine ⟨⟨(), ?_, hFollow⟩, trivial⟩
    change c.clock ≤ duration.val - 0
    rw [sub_zero]
    rcases hKind with ⟨-, hClock⟩ | ⟨-, hClock⟩
    · rw [hClock]
      exact hRegion.1
    · rw [hClock]
      exact duration.2

/-! ## Model 2: Delayed Response -/

/-- A flight with the pilot's remaining delay is the closed-form one. -/
theorem delayedFlight_solution (rv a : ℝ) (domain : DelayedEncounter → Prop)
    (encounter : Encounter) (delay : ℝ) (path : ℝ → DelayedEncounter) (T : ℝ)
    (hEvol : IsEvolution path (Evolvable.denotation (delayedFlight rv a)) domain
      ⟨encounter, delay⟩ T) :
    ∀ t ∈ Set.Icc 0 T, path t = ⟨flightAt rv a encounter t, delay - t⟩ := by
  intro t ht
  have hFlight : IsEvolution (fun τ => (path τ).toEncounter) (Evolvable.denotation (flight rv a))
      (fun _ => True) encounter T := by
    refine ⟨congrArg DelayedEncounter.toEncounter hEvol.1, fun _ _ => trivial, fun τ hτ => ?_⟩
    have h := hEvol.2.2 τ hτ
    exact h.fst.prodMk (h.snd.fst.prodMk h.snd.snd.fst)
  have hDelay : (path t).delay = delay - t :=
    Scalar.trajectory_eq T (fun t => (path t).delay) (fun t => delay - t)
      (fun _ => -1) (fun t ht => (hEvol.2.2 t ht).snd.snd.snd)
      (fun t _ => ((hasDerivAt_id t).const_sub delay).hasDerivWithinAt)
      (by simp [hEvol.1]) ht
  calc path t = ⟨(path t).toEncounter, (path t).delay⟩ := rfl
    _ = _ := by rw [flight_solution rv a _ encounter _ T hFlight t ht, hDelay]

/-- The closed-form flight with the pilot's remaining delay is a flight. -/
theorem delayedFlight_isEvolution (rv a : ℝ) (domain : DelayedEncounter → Prop)
    (encounter : Encounter) (delay T : ℝ)
    (hDomain : ∀ t ∈ Set.Icc 0 T, domain ⟨flightAt rv a encounter t, delay - t⟩) :
    IsEvolution (fun t => ⟨flightAt rv a encounter t, delay - t⟩)
      (Evolvable.denotation (delayedFlight rv a)) domain ⟨encounter, delay⟩ T := by
  refine ⟨by simp [flightAt], hDomain, fun t ht => ?_⟩
  have h := (flight_isEvolution rv a (fun _ => True) encounter T fun _ _ => trivial).2.2 t ht
  exact h.fst.prodMk (h.snd.fst.prodMk
    (h.snd.snd.prodMk ((hasDerivAt_id t).const_sub delay).hasDerivWithinAt))

theorem mem_delayedController {rp hp rv alo ad δ ε : ℝ} {advisory : Advisory}
    {encounter : Encounter} {d : ℝ} {c : DelayedCommand} :
    c ∈ SetM.run (delayedController rp hp rv alo ad δ ε advisory encounter d) ↔
      ((c.advisory = advisory ∧ c.delay = d) ∨
        ((c.delay = δ ∨ c.delay = δ + ε) ∧
          c.advisory.DelayedSafeFor encounter rp hp rv alo ad c.delay)) ∧
        -ad ≤ c.advisory.direction.sign * c.a ∧
        (0 ≤ c.delay ∨ c.advisory.IsSatisfiedLo encounter.v c.a alo) := by
  obtain ⟨⟨adv, a⟩, delay⟩ := c
  simp only [delayedController, bind_pure_comp, map_eq_bind_pure_comp, abort_bind,
    mem_run_bind, mem_run_choose, mem_run_ite, mem_run_ensure, mem_run_pure,
    mem_run_abort, and_false, or_false, true_and, exists_const, Bool.exists_bool,
    Bool.false_eq_true, false_and, false_or, not_false_eq_true, not_true_eq_false,
    DelayedCommand.mk.injEq, Command.mk.injEq]
  constructor
  · rintro (⟨x, hAcc, hTest, ⟨rfl, rfl⟩, rfl⟩ | ⟨x, y, hy, hS, z, hAcc, hTest, ⟨rfl, rfl⟩, rfl⟩)
    · exact ⟨Or.inl ⟨rfl, rfl⟩, hAcc, hTest⟩
    · exact ⟨Or.inr ⟨hy, hS⟩, hAcc, hTest⟩
  · rintro ⟨⟨rfl, rfl⟩ | ⟨hy, hS⟩, hAcc, hTest⟩
    · exact Or.inl ⟨a, hAcc, hTest, ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨adv, delay, hy, hS, a, hAcc, hTest, ⟨rfl, rfl⟩, rfl⟩

/-- An acceleration that follows the advisory just after time `d` follows it at `d`: the
condition is closed. -/
theorem isSatisfiedLo_of_later {advisory : Advisory} {v a alo d T : ℝ} (hdT : d < T)
    (h : ∀ t ∈ Set.Ioc d T, advisory.IsSatisfiedLo (v + a * t) a alo) :
    advisory.IsSatisfiedLo (v + a * d) a alo := by
  by_cases ha : alo ≤ advisory.direction.sign * a
  · exact Or.inr ha
  left
  have hClosed : IsClosed {t : ℝ | advisory.direction.sign * advisory.targetv ≤
      advisory.direction.sign * (v + a * t)} :=
    isClosed_le continuous_const (by fun_prop)
  have hd : d ∈ closure (Set.Ioc d T) := by
    rw [closure_Ioc hdT.ne]
    exact ⟨le_rfl, hdT.le⟩
  exact hClosed.closure_subset_iff.mpr (fun t ht => (h t ht).resolve_right ha) hd

/-- A flight that keeps within `ad` of the advisory's direction, and follows the advisory once the
delay has run out, keeps the advisory safe after the remaining delay. -/
theorem delayedSafeFor_flightAt {rp hp rv alo ad : ℝ} (halo : 0 < alo) {advisory : Advisory}
    {encounter : Encounter} {delay a T : ℝ} (hT : 0 ≤ T)
    (hAcc : -ad ≤ advisory.direction.sign * a)
    (hDom : ∀ t ∈ Set.Icc 0 T,
      0 ≤ delay - t ∨ advisory.IsSatisfiedLo (encounter.v + a * t) a alo)
    (hSafe : advisory.DelayedSafeFor encounter rp hp rv alo ad delay) :
    advisory.DelayedSafeFor (flightAt rv a encounter T) rp hp rv alo ad (delay - T) := by
  rw [Representation.delayedSafeFor_iff] at hSafe ⊢
  have hw := Representation.direction_valid advisory.direction
  by_cases hTd : T ≤ delay
  · exact Scalar.delayed_before_preserved rp hp rv alo ad _ _ _ _ _ delay a T halo hw hT hTd
      hAcc hSafe
  push Not at hTd
  have hFinish : advisory.IsSatisfiedLo (encounter.v + a * T) a alo :=
    (hDom T ⟨hT, le_rfl⟩).resolve_left (by linarith)
  have hStart : advisory.IsSatisfiedLo (encounter.v + a * max 0 delay) a alo := by
    rcases le_or_gt 0 delay with h0 | h0
    · rw [max_eq_right h0]
      exact isSatisfiedLo_of_later hTd fun t ht =>
        (hDom t ⟨h0.trans ht.1.le, ht.2⟩).resolve_left (by linarith [ht.1])
    · rw [max_eq_left h0.le]
      exact (hDom 0 ⟨le_rfl, hT⟩).resolve_left (by linarith)
  exact Scalar.delayed_after_preserved rp hp rv alo ad _ _ _ _ _ delay a T halo hw
    (max_le hT hTd.le) hAcc hStart hFinish hSafe

/-- The safety argument of Model 2: the displayed advisory stays safe after the remaining
delay. -/
theorem delayed_safety (rp hp rv alo ad δ : ℝ) (ε : PosReal) (hBounds : Bounds rp hp rv alo) :
    (delayedModel rp hp rv alo ad δ ε).Safety
      (fun _ c s => DelayedRegion rp hp rv alo ad c.advisory s) := by
  refine { controller := ?_ }
  rintro k c ⟨s, delay⟩ t hs c' hc'
  have hc := mem_delayedController.mp hc'
  have hInit : DelayedRegion rp hp rv alo ad c'.advisory ⟨s, c'.delay⟩ := by
    rcases hc.1 with ⟨h, hDelay⟩ | ⟨_, h⟩
    · rw [h, hDelay]
      exact hs
    · exact h
  rintro ⟨⟩ ⟨s₀, d₀⟩ ⟨rfl, rfl⟩ ⟨⟨s', delay'⟩, d'⟩ hs'
  obtain ⟨path, hd, h0, hODE, hDom, hEnd⟩ := mem_evolve_clocked _ _ hs'
  have hSol := delayedFlight_solution rv c'.a (fun _ => True) s c'.delay path d'
    ⟨h0, fun _ _ => trivial, hODE⟩
  have hFollow : ∀ t ∈ Set.Icc 0 d',
      0 ≤ c'.delay - t ∨ c'.advisory.IsSatisfiedLo (s.v + c'.a * t) c'.a alo := by
    intro t ht
    have h := (hDom t ht).1
    rw [hSol t ht] at h
    exact (show t ≤ (ε : ℝ) ∧
      (0 ≤ c'.delay - t ∨ c'.advisory.IsSatisfiedLo (s.v + c'.a * t) c'.a alo) from h).2
  rw [hSol d' ⟨hd, le_rfl⟩] at hEnd
  obtain ⟨rfl, rfl⟩ := DelayedEncounter.mk.inj hEnd
  exact delayedSafeFor_flightAt (encounter := s) (a := c'.a) hBounds.2.2.2 hd hc.2.1 hFollow
    hInit

theorem delayed_safe (rp hp rv alo ad δ : ℝ) (ε : PosReal) (hBounds : Bounds rp hp rv alo) :
    ∀ x, DelayedRegion rp hp rv alo ad x.command.advisory x.state →
      ∀ y ∈ SetM.run ((delayedModel rp hp rv alo ad δ ε).program x),
        DelayedSafe rp hp rv alo ad y.command.advisory y.state := by
  intro x hx y hy
  have hRegion := (delayed_safety rp hp rv alo ad δ ε hBounds).ensures x hx y hy
  obtain ⟨_, _, ⟨⟨r, h, v⟩, delay⟩, _⟩ := y
  refine ⟨?_, hRegion⟩
  have hSafe : _ := hRegion
  change ACASX.Advisory.DelayedSafeFor _ ⟨r, h, v⟩ rp hp rv alo ad delay at hSafe
  rw [Representation.delayedSafeFor_iff] at hSafe
  exact Scalar.delayed_noNMAC rp hp rv alo ad r h v _ _ delay hBounds.2.2.2
    (Representation.direction_valid _) hSafe

/-- From every configuration a run gains `ε`: ACAS X keeps the advisory and its countdown, and
the pilot accelerates towards the target by `max alo (-ad)`, which follows the advisory and
keeps within `ad` of its direction. -/
theorem delayed_gain (rp hp rv alo ad δ : ℝ) (ε : PosReal) :
    ∀ x : Config Unit DelayedCommand DelayedEncounter, (delayPlant rv).domain x.context x.state →
      ∃ y ∈ SetM.run ((delayedModel rp hp rv alo ad δ ε).program x), x.time + ε ≤ y.time := by
  rintro ⟨k, c, ⟨s, delay⟩, t⟩ _
  let c' : DelayedCommand :=
    { advisory := c.advisory, a := c.advisory.direction.sign * max alo (-ad), delay := delay }
  have hAcc : c'.advisory.direction.sign * c'.a = max alo (-ad) := sign_mul_sign_mul _ _
  have hFollow : ∀ v, c'.advisory.IsSatisfiedLo v c'.a alo :=
    fun _ => Or.inr (hAcc ▸ le_max_left _ _)
  have hStep := (delayedModel rp hp rv alo ad δ ε).mem_step_of_evolution ⟨k, c, ⟨s, delay⟩, t⟩
    (c := c') (Set.mem_singleton _)
    (mem_delayedController.mpr
      ⟨Or.inl ⟨rfl, rfl⟩, hAcc ▸ le_max_right _ _, Or.inr (hFollow _)⟩)
    ε.2.le () (delayedFlight_isEvolution rv c'.a _ s delay ε fun _ _ => trivial)
    (fun τ hτ => ⟨hτ.2, Or.inr (hFollow _)⟩)
  exact ⟨_, (delayedModel rp hp rv alo ad δ ε).mem_program_step
    ((delayedModel rp hp rv alo ad δ ε).mem_program_self _) hStep, le_rfl⟩

theorem delayed_timeLockFree (rp hp rv alo ad δ : ℝ) (ε : PosReal) :
    ∀ x : Config Unit DelayedCommand DelayedEncounter,
      ∀ y ∈ SetM.run ((delayedModel rp hp rv alo ad δ ε).program x),
        (delayedModel rp hp rv alo ad δ ε).TimeLockFree y := by
  intro x y _
  refine (delayedModel rp hp rv alo ad δ ε).timeLockFree_of_uniform ε.2
    (delayed_gain rp hp rv alo ad δ ε) ?_
  refine (delayedModel rp hp rv alo ad δ ε).ready_of_no_interrupt rfl fun k _ c hc => ?_
  rw [TriggeredModel.flow_nonempty_iff]
  obtain ⟨_, _, ⟨⟨r, h, v⟩, delay⟩, _⟩ := y
  exact ⟨⟨(), ε.2.le, (mem_delayedController.mp hc).2.2⟩, trivial⟩

/-! ## Configurations -/

/-- An intruder behind the ownship: horizontally farther than `rp`, and moving away. -/
def receding (rp : ℝ) : Encounter := ⟨-(rp + 1), 0, 0⟩

/-- Ownship and intruder at one place. -/
def collision : Encounter := ⟨0, 0, 0⟩

theorem collision_nmac {rp hp rv alo : ℝ} (hBounds : Bounds rp hp rv alo) :
    ¬ NoNMAC rp hp collision := by
  rintro (h | h) <;> simp only [abs_zero] at h <;> linarith [hBounds.1, hBounds.2.1]

/-- An intruder behind the ownship stays horizontally farther than `rp`. -/
theorem separated_of_behind {rp hp rv alo : ℝ} (hBounds : Bounds rp hp rv alo) {r t : ℝ}
    (hr : r < -rp) (ht : 0 ≤ t) : rp < |r - rv * t| := by
  rw [abs_of_neg (by nlinarith [hBounds.1, hBounds.2.2.1])]
  nlinarith [hBounds.2.2.1]

/-- Every advisory is safe if followed forever with an intruder behind the ownship. -/
theorem loSafeFor_of_behind {rp hp rv alo : ℝ} (hBounds : Bounds rp hp rv alo)
    (advisory : Advisory) {encounter : Encounter} (hr : encounter.r < -rp) :
    advisory.LoSafeFor encounter rp hp rv alo := fun t hn hA =>
  Or.inl (separated_of_behind hBounds hr (Scalar.A_time_nonneg alo t hn _ _ _ hBounds.2.2.2 hA))

theorem loSafeFor_receding {rp hp rv alo : ℝ} (hBounds : Bounds rp hp rv alo)
    (advisory : Advisory) : advisory.LoSafeFor (receding rp) rp hp rv alo :=
  loSafeFor_of_behind hBounds advisory (by change -(rp + 1) < -rp; linarith)

/-- Every advisory is safeable with an intruder behind the ownship. -/
theorem safeableFor_receding {rp hp rv alo aup : ℝ} (hBounds : Bounds rp hp rv alo)
    (advisory : TwoSidedAdvisory) (duration : Duration) (vloEx vupEx : ℝ) :
    advisory.SafeableFor (receding rp) rp hp rv alo aup duration 0 vloEx vupEx := by
  refine Or.inl ⟨loSafeForWithin_of_loSafeFor _ _ (loSafeFor_receding hBounds _),
    fun hn vn _ => loSafeFor_of_behind hBounds _ ?_⟩
  change -(rp + 1) - rv * (duration.val - 0) < -rp
  nlinarith [hBounds.2.2.1, duration.2]

theorem immediate_verified (rp hp rv alo : ℝ) (hBounds : Bounds rp hp rv alo) :
    (immediateModel rp hp rv alo).Verified
      (pre := fun x => x.command.advisory.LoSafeFor x.state rp hp rv alo)
      (post := fun x =>
        NoNMAC rp hp x.state ∧ x.command.advisory.LoSafeFor x.state rp hp rv alo) where
  safe := immediate_safe rp hp rv alo hBounds
  timeLockFree x _ := immediate_timeLockFree rp hp rv alo x
  nontrivial := ⟨⟨(), ⟨⟨.up, 0⟩, 0⟩, receding rp, 0⟩, ⟨(), ⟨⟨.up, 0⟩, 0⟩, collision, 0⟩,
    loSafeFor_receding hBounds _, fun h => collision_nmac hBounds h.1⟩

theorem delayed_verified (rp hp rv alo ad δ : ℝ) (ε : PosReal) (hBounds : Bounds rp hp rv alo) :
    (delayedModel rp hp rv alo ad δ ε).Verified
      (pre := fun x => DelayedRegion rp hp rv alo ad x.command.advisory x.state)
      (post := fun x => DelayedSafe rp hp rv alo ad x.command.advisory x.state) where
  safe := delayed_safe rp hp rv alo ad δ ε hBounds
  timeLockFree x _ := delayed_timeLockFree rp hp rv alo ad δ ε x
  nontrivial := by
    refine ⟨⟨(), ⟨⟨⟨.up, 0⟩, 0⟩, 0⟩, ⟨receding rp, 0⟩, 0⟩,
      ⟨(), ⟨⟨⟨.up, 0⟩, 0⟩, 0⟩, ⟨collision, 0⟩, 0⟩, ?_, fun h => collision_nmac hBounds h.1⟩
    change Advisory.DelayedSafeFor _ (receding rp) rp hp rv alo ad 0
    rw [Representation.delayedSafeFor_iff, Scalar.delayed_nonpos _ _ _ _ _ _ _ _ _ _ _
      hBounds.2.2.2 le_rfl, ← Representation.loSafeFor_iff]
    exact loSafeFor_receding hBounds _

theorem twoSided_verified (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (hBounds : Bounds rp hp rv alo) :
    (twoSidedModel rp hp rv alo aup haup).Verified
      (pre := fun x => x.command.advisory.SafeFor x.state rp hp rv alo aup)
      (post := fun x => NoNMAC rp hp x.state) where
  safe := twoSided_safe rp hp rv alo aup haup hBounds
  timeLockFree x _ := twoSided_timeLockFree rp hp rv alo aup haup hBounds.2.2.2 x
  nontrivial := ⟨⟨(), ⟨⟨⟨.up, 0, 0⟩, le_rfl⟩, 0⟩, receding rp, 0⟩,
    ⟨(), ⟨⟨⟨.up, 0, 0⟩, le_rfl⟩, 0⟩, collision, 0⟩,
    Or.inl (loSafeFor_receding hBounds _), collision_nmac hBounds⟩

theorem safeable_verified (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (duration : Duration)
    (escape : EscapeSpeeds) (hBounds : Bounds rp hp rv alo) (hDuration : 0 < duration.val)
    (hEscape : escape.reverse ≤ escape.strengthen) :
    (safeableModel rp hp rv alo aup haup duration escape).Verified
      (pre := fun x => SafeableRegion rp hp rv alo aup duration escape x.command.advisory x.state)
      (post := fun x =>
        SafeableSafe rp hp rv alo aup duration escape x.command.advisory x.state) where
  safe := safeable_safe rp hp rv alo aup haup duration escape hBounds
  timeLockFree :=
    safeable_timeLockFree rp hp rv alo aup haup duration escape hBounds hDuration hEscape
  nontrivial := ⟨⟨(), ⟨⟨⟨⟨.up, 0, 0⟩, le_rfl⟩, 0⟩, 0⟩, ⟨receding rp, 0⟩, 0⟩,
    ⟨(), ⟨⟨⟨⟨.up, 0, 0⟩, le_rfl⟩, 0⟩, 0⟩, ⟨collision, 0⟩, 0⟩,
    ⟨duration.2, safeableFor_receding hBounds _ duration _ _⟩,
    fun h => collision_nmac hBounds h.1⟩

end ACASX.Structured
