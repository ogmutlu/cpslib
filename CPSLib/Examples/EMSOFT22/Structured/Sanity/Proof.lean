import CPSLib.Examples.EMSOFT22.Structured.Proof

/-!
# Proofs of the sanity claims for the EMSOFT22 train controllers, as hybrid models

This file imports the proofs of the verified claims (`CPSLib.Examples.EMSOFT22.Structured.Proof`),
not `Challenge.lean` or `Sanity/Challenge.lean`, and repeats the specifications of
`Sanity/Challenge.lean`. Each kind of claim is proved once for every train model
(`trainModel_canReach_hold`, `trainModel_canReach_drive`, `trainModel_testNeeded`); the five
controllers then only supply facts about their stopping distance at rest.

- Holding (`*_canReach_hold`): a stopped train can always hold, with a flow of length zero. A
  train at rest far enough before `e` is initial and stopped, so the condition occurs.
- Free driving (`*_canReach_drive`): every run keeps `0 ≤ v`, the plant's domain
  (`program_invariant`, `step_domain`). So where the stopping distance fits, the controller drives
  with `al`, the air brakes are released, and a flow of length zero can start. The condition occurs
  at rest far enough before `e`, since the stopping distance at rest is bounded wherever the train
  is. The conservative one does not depend on the position. The slope-and-curve one is below it
  (`stopDistSlope_rest`), the air-brake-aware one is below the braking distance from the
  conservative speed bound (`stopDistAir_rest`, by `Braking.air_mono`), and the guarded Taylor
  one is below the air-brake-aware one (`stopDistGuardedTaylor_le`).
- The test is needed (`*_testNeeded`): the unchecked controller makes every decision of the
  model's controller (`decision_cases`). Without the test, a train at rest just before `e` drives
  off with `al := (amax + ms - mc) / 2` and passes `e`. Under `TrackBounds` the locomotive
  overcomes the steepest uphill slope and curve by `c := (amax - ms + mc) / 2 > 0`, so while the
  train is slow it speeds up by at least `c / 2` on every track. Within a time `τ ≤ T` that does
  not depend on where it starts, it advances by `δ := c / 4 * τ ^ 2` (`driving_flow`).
  Picard-Lindelöf gives this flow for the driving ODE with the speed clamped to `[0, V]`, as
  `braking_flow` does for braking; along the solution the clamp does nothing. The train starts at
  rest `δ` before `e`, which is initial since its braking distance at rest is `0`
  (`brakeDistConservative_zero`, `brakeDistAir_zero`).
-/

open CPSLib

namespace EMSOFT22.Structured

noncomputable section

/-! ## Specifications -/

/-- The stopping distance `stopDist` fits before the end of movement authority `e`: the test of
free driving passes. -/
def Fits (stopDist : ℝ → ℝ → ℝ) (e : ℝ) : TrainState → Prop
  | { p, v, .. } => stopDist p v < e - p

/-- The train is stopped. -/
def Stopped : TrainState → Prop
  | { v, .. } => v = 0

/-- Model 1's control cycle without the stopping-distance test: drive with any acceleration in
`[-bmax, amax)`, brake, or hold a stopped train. -/
def uncheckedController (params : Parameters) : Controller Unit TrainState Decision :=
  fun _ _ { v, .. } _ => do
    let free ← choose Bool
    if free then
      let al ← choose ℝ
      unless -params.bmax ≤ al ∧ al < params.amax do abort
      return .drive al
    else
      let stay ← choose Bool
      if stay then
        unless v = 0 do abort
        return .hold
      else
        return .brake

/-! ## Decisions -/

/-- The controller lets the train drive with `al` when its test passes. -/
theorem drive_mem (params : Parameters) (stopDist : ℝ → ℝ → ℝ) (e p v al : ℝ)
    (hFits : stopDist p v < e - p) (hal : -params.bmax ≤ al ∧ al < params.amax) :
    Decision.drive al ∈ SetM.run (trainController params stopDist e p v) := by
  simp only [trainController, mem_run_bind, mem_run_choose, true_and]
  refine ⟨true, ?_⟩
  simp only [hFits, ite_true, mem_run_bind, mem_run_choose, true_and]
  exact ⟨al, by simp [hal]⟩

/-- The unchecked controller drives with every acceleration in `[-bmax, amax)`. -/
theorem unchecked_drive_mem (params : Parameters) (k : Unit) (c : Decision) (s : TrainState)
    (t al : ℝ) (hal : -params.bmax ≤ al ∧ al < params.amax) :
    Decision.drive al ∈ SetM.run (uncheckedController params k c s t) := by
  obtain ⟨p, v, ab⟩ := s
  simp only [uncheckedController, mem_run_bind, mem_run_choose, true_and]
  refine ⟨true, ?_⟩
  simp only [ite_true, mem_run_bind, mem_run_choose, true_and]
  exact ⟨al, by simp [hal]⟩

/-- The unchecked controller can brake. -/
theorem unchecked_brake_mem (params : Parameters) (k : Unit) (c : Decision) (s : TrainState)
    (t : ℝ) : Decision.brake ∈ SetM.run (uncheckedController params k c s t) := by
  obtain ⟨p, v, ab⟩ := s
  simp only [uncheckedController, mem_run_bind, mem_run_choose, true_and]
  refine ⟨false, ?_⟩
  simp

/-- The unchecked controller can hold a stopped train. -/
theorem unchecked_hold_mem (params : Parameters) (k : Unit) (c : Decision) (p ab t : ℝ) :
    Decision.hold ∈ SetM.run (uncheckedController params k c ⟨p, 0, ab⟩ t) := by
  simp only [uncheckedController, mem_run_bind, mem_run_choose, true_and]
  refine ⟨false, ?_⟩
  simp

/-- The unchecked controller makes every decision of the model's controller. -/
theorem unchecked_relaxes (params : Parameters) (track : Track) (hT : 0 < params.T)
    (stopDist : ℝ → ℝ → ℝ) (e : ℝ) (k : Unit) (c : Decision) (s : TrainState) (t : ℝ) :
    SetM.run ((trainModel params track hT stopDist e).controller k c s t) ⊆
      SetM.run (uncheckedController params k c s t) := by
  obtain ⟨p, v, ab⟩ := s
  intro c' hc'
  rcases decision_cases params stopDist e p v c' hc' with
    ⟨al, rfl, -, hlo, hhi⟩ | rfl | ⟨rfl, rfl⟩
  · exact unchecked_drive_mem params k c _ t al ⟨hlo, hhi⟩
  · exact unchecked_brake_mem params k c _ t
  · exact unchecked_hold_mem params k c p ab t

/-! ## Generic claims about the train model -/

/-- Staying where it is for no time solves every ODE. -/
theorem stay_isEvolution {D S : Type} [Evolvable D S] (ode : D) (domain : S → Prop) (s : S)
    (h : domain s) : IsEvolution (fun _ => s) (Evolvable.denotation ode) domain s 0 :=
  ⟨rfl, fun _ _ => h, Evolvable.zero_duration ode s⟩

/-- A train at rest with released air brakes is initial if its braking distance at rest fits. -/
theorem initial_rest (brakeDist : ℝ → ℝ) (e p : ℝ) (h : brakeDist 0 < e - p) :
    Initial brakeDist e ⟨p, 0, 0⟩ :=
  ⟨le_rfl, rfl, h⟩

/-- Whenever on a run the train is stopped, it can hold: the controller holds a stopped train,
with a flow of length zero. -/
theorem trainModel_canReach_hold (params : Parameters) (track : Track) (hT : 0 < params.T)
    (stopDist : ℝ → ℝ → ℝ) (e : ℝ) (brakeDist : ℝ → ℝ) :
    (trainModel params track hT stopDist e).CanReach
      (pre := fun x => Initial brakeDist e x.state)
      (condition := fun x => Stopped x.state)
      (goal := fun x => x.command = .hold) := by
  let m := trainModel params track hT stopDist e
  refine HybridModel.CanReach.of_everywhere (fun y hy => ?_)
    ⟨⟨(), .hold, ⟨e - (brakeDist 0 + 1), 0, 0⟩, 0⟩,
      initial_rest brakeDist e _ (by linarith), _, m.mem_program_self _, rfl⟩
  obtain ⟨⟨⟩, c, ⟨p, v, ab⟩, t⟩ := y
  change v = 0 at hy
  subst hy
  have hStep := m.mem_step_of_evolution ⟨(), c, ⟨p, 0, ab⟩, t⟩ (k := ()) (c := .hold)
    (Set.mem_singleton _) (hold_mem params stopDist e p) le_rfl hT.le
    (stay_isEvolution _ _ (⟨p, 0, ab⟩ : TrainState) le_rfl)
  exact ⟨_, m.mem_program_step (m.mem_program_self _) hStep, rfl⟩

/-- Whenever on a run the stopping distance fits, the train can drive with `al`: the run keeps
`0 ≤ v`, so after the decision a flow of length zero can start. A stopping distance bounded at
rest fits at rest far enough before `e`. -/
theorem trainModel_canReach_drive (params : Parameters) (track : Track) (hT : 0 < params.T)
    (stopDist : ℝ → ℝ → ℝ) (e : ℝ) (brakeDist : ℝ → ℝ) (al : ℝ)
    (hal : -params.bmax ≤ al ∧ al < params.amax) (B : ℝ) (hRest : ∀ p, stopDist p 0 ≤ B) :
    (trainModel params track hT stopDist e).CanReach
      (pre := fun x => Initial brakeDist e x.state)
      (condition := fun x => Fits stopDist e x.state)
      (goal := fun x => x.command = .drive al) := by
  let m := trainModel params track hT stopDist e
  refine ⟨fun x hx y hy hFits => ?_, ?_⟩
  · have hStart : (trainPlant params track).domain x.context x.state := by
      obtain ⟨k, c, ⟨p, v, ab⟩, t⟩ := x
      exact hx.1
    have hDomain := m.program_invariant
      (fun z => (trainPlant params track).domain z.context z.state)
      (fun z _ => m.step_domain z) x hStart y hy
    obtain ⟨⟨⟩, c, ⟨p, v, ab⟩, t⟩ := y
    have hStep := m.mem_step_of_evolution ⟨(), c, ⟨p, v, ab⟩, t⟩ (k := ()) (c := .drive al)
      (Set.mem_singleton _) (drive_mem params stopDist e p v al hFits hal) le_rfl hT.le
      (stay_isEvolution _ _ (⟨p, v, 0⟩ : TrainState) hDomain)
    exact ⟨_, m.mem_program_step (m.mem_program_self _) hStep, rfl⟩
  · have hB := le_abs_self B
    have hD := le_abs_self (brakeDist 0)
    refine ⟨⟨(), .hold, ⟨e - (|B| + |brakeDist 0| + 1), 0, 0⟩, 0⟩,
      initial_rest brakeDist e _ (by linarith [abs_nonneg B]), _, m.mem_program_self _, ?_⟩
    change stopDist _ 0 < e - (e - (|B| + |brakeDist 0| + 1))
    linarith [hRest (e - (|B| + |brakeDist 0| + 1)), abs_nonneg (brakeDist 0)]

/-- From rest, the train drives off with `al := (amax + ms - mc) / 2`, on every track within
`TrackBounds`. The locomotive overcomes the steepest uphill slope and curve by
`c := (amax - ms + mc) / 2 > 0`, so while the train is slower than a small speed `V` it speeds up
by at least `c / 2`, whatever the track. Within the time `τ := min T (V / (al + ms))` it stays
below `V` and advances by `c / 4 * τ ^ 2`, wherever it starts. Picard-Lindelöf gives the flow,
for the ODE with the speed clamped to `[0, V]`; along the solution the clamp does nothing. -/
theorem driving_flow (params : Parameters) (track : Track) (hT : TrackBounds params track) :
    ∃ al, (-params.bmax ≤ al ∧ al < params.amax) ∧ ∃ δ, 0 < δ ∧ ∀ p₀ : ℝ,
      ∃ τ ∈ Set.Icc 0 params.T, ∃ traj : ℝ → TrainState,
        IsEvolution traj (Evolvable.denotation ((trainPlant params track).dynamics () (.drive al)))
          ((trainPlant params track).domain ()) ⟨p₀, 0, 0⟩ τ ∧ p₀ + δ ≤ (traj τ).p := by
  obtain ⟨hB, -, hamc, hh, hmc, hcc, hCurveLow, hSlopeLip, hCurveLip⟩ := hT
  obtain ⟨hamax, hbmax, ha1, ha2, hms, hT, -, habmax, -, hSlope, hCurve⟩ := hB
  -- The acceleration, its margin `c` over the steepest uphill slope and curve, and its bound `A`.
  set al := (params.amax + params.ms - params.mc) / 2 with hal_def
  set c := al - params.ms + params.mc with hc_def
  have hc : 0 < c := by rw [hc_def, hal_def]; linarith
  set A := al + params.ms with hA_def
  have hA : 0 < A := by rw [hA_def, hal_def]; linarith
  -- Below the speed `V`, resistance takes at most `c / 2`.
  set k := -params.a1 - params.a2 with hk_def
  have hk : 0 < k := by rw [hk_def]; linarith
  set V := min 1 (c / (2 * k)) with hV_def
  have hV : 0 < V := lt_min one_pos (by positivity)
  have hV1 : V ≤ 1 := min_le_left _ _
  have hVk : k * V ≤ c / 2 := by
    calc k * V ≤ k * (c / (2 * k)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le
      _ = c / 2 := by field_simp
  -- The duration, within which the speed stays below `V`.
  set τ := min params.T (V / A) with hτ_def
  have hτ : 0 < τ := lt_min hT (div_pos hV hA)
  have hτT : τ ≤ params.T := min_le_left _ _
  have hτV : A * τ ≤ V := by
    calc A * τ ≤ A * (V / A) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le
      _ = V := by field_simp
  refine ⟨al, ⟨by rw [hal_def]; linarith, by rw [hal_def]; linarith⟩, c / 4 * τ ^ 2,
    by positivity, fun p₀ => ?_⟩
  -- The driving ODE with the speed clamped to `[0, V]`.
  let clamp : ℝ → ℝ := fun v => max 0 (min v V)
  have hClamp : ∀ v, 0 ≤ clamp v ∧ clamp v ≤ V :=
    fun v => ⟨le_max_left _ _, max_le hV.le (min_le_right _ _)⟩
  have hClampLip : ∀ v w, |clamp v - clamp w| ≤ |v - w| := by
    intro v w
    have h := ((LipschitzWith.id.min_const V).const_max 0).dist_le_mul v w
    simpa [Real.dist_eq, clamp] using h
  have hSqLip : ∀ v w, |clamp v ^ 2 - clamp w ^ 2| ≤ 2 * V * |v - w| := by
    intro v w
    obtain ⟨hv0, hvV⟩ := hClamp v
    obtain ⟨hw0, hwV⟩ := hClamp w
    have hFactor : clamp v ^ 2 - clamp w ^ 2 = (clamp v + clamp w) * (clamp v - clamp w) := by
      ring
    rw [hFactor, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) (hClampLip v w) (abs_nonneg _) (by positivity)
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ x =>
    (clamp x.2, acceleration params track al x.1 (clamp x.2))
  set K := params.hmax + params.ccft + 1 - params.a1 - 2 * params.a2 * V with hK_def
  have hK1 : 1 ≤ K := by
    have : 0 ≤ -params.a2 * V := mul_nonneg (by linarith) hV.le
    linarith
  have hK : 0 ≤ K := by linarith
  have hLip : ∀ t, LipschitzWith ⟨K, hK⟩ (f t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    obtain ⟨p, v⟩ := x
    obtain ⟨q, w⟩ := y
    simp only [Prod.dist_eq, Real.dist_eq, f, acceleration, resistance]
    change _ ≤ K * max |p - q| |v - w|
    set D := max |p - q| |v - w|
    have hP : |p - q| ≤ D := le_max_left _ _
    have hW : |v - w| ≤ D := le_max_right _ _
    have hD : 0 ≤ D := hP.trans' (abs_nonneg _)
    have h1 := hClampLip v w
    have h2 := hSqLip v w
    have h3 : |track.slope p - track.slope q| ≤ params.hmax * D :=
      (hSlopeLip p q).trans (mul_le_mul_of_nonneg_left hP hh)
    have h4 : |track.curve p - track.curve q| ≤ params.ccft * D :=
      (hCurveLip p q).trans (mul_le_mul_of_nonneg_left hP hcc)
    have h5 : |params.a1 * clamp v - params.a1 * clamp w| ≤ -params.a1 * D := by
      rw [← mul_sub, abs_mul, abs_of_neg ha1]
      exact mul_le_mul_of_nonneg_left (h1.trans hW) (by linarith)
    have h6 : |params.a2 * clamp v ^ 2 - params.a2 * clamp w ^ 2| ≤ -params.a2 * (2 * V * D) := by
      rw [← mul_sub, abs_mul, abs_of_neg ha2]
      exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hW (by positivity)))
        (by linarith)
    refine max_le ?_ ?_
    · calc |clamp v - clamp w| ≤ 1 * D := by linarith
        _ ≤ K * D := mul_le_mul_of_nonneg_right hK1 hD
    · have hSplit : al + track.slope p + (params.a1 * clamp v + params.a2 * clamp v ^ 2) +
          track.curve p - (al + track.slope q + (params.a1 * clamp w + params.a2 * clamp w ^ 2) +
          track.curve q) =
          (track.slope p - track.slope q) + (params.a1 * clamp v - params.a1 * clamp w) +
          (params.a2 * clamp v ^ 2 - params.a2 * clamp w ^ 2) +
          (track.curve p - track.curve q) := by ring
      rw [hSplit]
      have hKD : K * D = params.hmax * D + params.ccft * D + D + -params.a1 * D +
          -params.a2 * (2 * V * D) := by
        rw [hK_def]
        ring
      rw [hKD]
      obtain ⟨h3l, h3r⟩ := abs_le.mp h3
      obtain ⟨h4l, h4r⟩ := abs_le.mp h4
      obtain ⟨h5l, h5r⟩ := abs_le.mp h5
      obtain ⟨h6l, h6r⟩ := abs_le.mp h6
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- The clamped acceleration lies in `[c / 2, A]`.
  have hAccBounds : ∀ t x, c / 2 ≤ (f t x).2 ∧ (f t x).2 ≤ A := by
    intro t x
    obtain ⟨p, v⟩ := x
    obtain ⟨hc0, hcV⟩ := hClamp v
    have hS := abs_le.mp (hSlope p)
    have hR1 : params.a1 * V ≤ params.a1 * clamp v := mul_le_mul_of_nonpos_left hcV ha1.le
    have hR2 : params.a1 * clamp v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha1.le hc0
    have hSq : clamp v ^ 2 ≤ V := by nlinarith
    have hR3 : params.a2 * V ≤ params.a2 * clamp v ^ 2 := mul_le_mul_of_nonpos_left hSq ha2.le
    have hR4 : params.a2 * clamp v ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha2.le (sq_nonneg _)
    have hkV : k * V = -params.a1 * V - params.a2 * V := by rw [hk_def]; ring
    simp only [f, acceleration, resistance]
    constructor <;> linarith [hCurveLow p, hCurve p]
  have hNorm : ∀ t ∈ Set.Icc 0 τ, ∀ x : ℝ × ℝ, ‖f t x‖ ≤ V + A := by
    intro t _ x
    obtain ⟨hLow, hUp⟩ := hAccBounds t x
    obtain ⟨hc0, hcV⟩ := hClamp x.2
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  -- Picard-Lindelöf gives a solution of the clamped ODE until `τ`.
  have hL : 0 ≤ V + A := by linarith
  have hPL : IsPicardLindelof f (tmin := 0) (tmax := τ) ⟨0, le_rfl, hτ.le⟩ (p₀, 0)
      ⟨(V + A) * τ, mul_nonneg hL hτ.le⟩ 0 ⟨V + A, hL⟩ ⟨K, hK⟩ := by
    refine ⟨fun t _ => (hLip t).lipschitzOnWith, fun x _ => ?_, fun t ht x _ => hNorm t ht x, ?_⟩
    · exact continuousOn_const
    · change (V + A) * max (τ - 0) (0 - 0) ≤ (V + A) * τ - 0
      simp [hτ.le]
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change α 0 = (p₀, 0) at hα0
  have hPosition : ∀ t ∈ Set.Icc 0 τ,
      HasDerivWithinAt (fun s => (α s).1) (clamp (α t).2) (Set.Icc 0 τ) t :=
    fun t ht => OdeDeriv.hasDerivWithinAt_fst (hα t ht)
  have hVelocity : ∀ t ∈ Set.Icc 0 τ,
      HasDerivWithinAt (fun s => (α s).2) (f t (α t)).2 (Set.Icc 0 τ) t :=
    fun t ht => OdeDeriv.hasDerivWithinAt_snd (hα t ht)
  -- The speed grows at least as `c / 2 * t` and at most as `A * t`, so it stays in `[0, V]`.
  have hSpeedLow : ∀ t ∈ Set.Icc 0 τ, c / 2 * t ≤ (α t).2 := by
    have h := le_start_of_deriv_nonpos (fun s => c / 2 * s - (α s).2)
      (fun s => c / 2 - (f s (α s)).2) (fun s hs => by
        convert ((hasDerivWithinAt_id s _).const_mul (c / 2)).sub (hVelocity s hs) using 1
        · funext u
          simp
        · ring)
      (fun s _ => by linarith [(hAccBounds s (α s)).1])
    intro t ht
    have h' := h t ht
    simp only [hα0, mul_zero, sub_zero] at h'
    linarith
  have hSpeedUp : ∀ t ∈ Set.Icc 0 τ, (α t).2 ≤ V := by
    have h := le_start_of_deriv_nonpos (fun s => (α s).2 - A * s)
      (fun s => (f s (α s)).2 - A) (fun s hs => by
        convert (hVelocity s hs).sub ((hasDerivWithinAt_id s _).const_mul A) using 1
        · funext u
          simp
        · ring)
      (fun s _ => by linarith [(hAccBounds s (α s)).2])
    intro t ht
    have h' := h t ht
    simp only [hα0, mul_zero, sub_zero] at h'
    have : A * t ≤ A * τ := mul_le_mul_of_nonneg_left ht.2 hA.le
    linarith
  have hClampEq : ∀ t ∈ Set.Icc 0 τ, clamp (α t).2 = (α t).2 := by
    intro t ht
    have h0 : 0 ≤ (α t).2 := le_trans (by nlinarith [ht.1]) (hSpeedLow t ht)
    change max 0 (min (α t).2 V) = (α t).2
    rw [min_eq_left (hSpeedUp t ht), max_eq_right h0]
  -- So the train advances by at least `c / 4 * τ ^ 2`.
  have hAdvance : p₀ + c / 4 * τ ^ 2 ≤ (α τ).1 := by
    have h := le_start_of_deriv_nonpos (fun s => c / 4 * s ^ 2 - (α s).1)
      (fun s => c / 2 * s - clamp (α s).2) (fun s hs => by
        convert (((hasDerivWithinAt_id s _).pow 2).const_mul (c / 4)).sub (hPosition s hs)
          using 1
        · funext u
          simp
        · simp
          ring)
      (fun s hs => by linarith [hSpeedLow s hs, hClampEq s hs])
    have h' := h τ ⟨hτ.le, le_rfl⟩
    simp only [hα0] at h'
    linarith
  refine ⟨τ, ⟨hτ.le, hτT⟩, fun t => ⟨(α t).1, (α t).2, 0⟩, ⟨?_, ?_, ?_⟩, hAdvance⟩
  · simp [hα0]
  · intro t ht
    exact le_trans (by nlinarith [ht.1]) (hSpeedLow t ht)
  · intro t ht
    have hA' := hα t ht
    have hD := (OdeDeriv.hasDerivWithinAt_fst hA').prodMk
      ((OdeDeriv.hasDerivWithinAt_snd hA').prodMk (hasDerivWithinAt_const t (Set.Icc 0 τ) (0 : ℝ)))
    convert hD using 1
    simp only [trainPlant, trainODE, f, hClampEq t ht, max_eq_left habmax.le, add_zero,
      ODEState.toFields, ODEState.ofFields]

/-- Without its stopping-distance test, the controller of a train model drives past `e`, on every
track within `TrackBounds`, for a braking distance that vanishes at rest: the train starts at rest
`δ` before `e` and drives off for the flow of `driving_flow`. -/
theorem trainModel_testNeeded (params : Parameters) (track : Track) (hT : 0 < params.T)
    (stopDist : ℝ → ℝ → ℝ) (e : ℝ) (brakeDist : ℝ → ℝ) (hBounds : TrackBounds params track)
    (hRest : brakeDist 0 = 0) :
    (trainModel params track hT stopDist e).ControllerNeeded
      (pre := fun x => Initial brakeDist e x.state)
      (post := fun x => WithinAuthority e x.state)
      (relaxed := uncheckedController params) := by
  have hRelaxes := unchecked_relaxes params track hT stopDist e
  refine ⟨hRelaxes, ?_⟩
  let m : SimpleTimeTriggeredModel (trainPlant params track) :=
    { trainModel params track hT stopDist e with
      controller := uncheckedController params
      controller_total := fun k c s t =>
        ((trainModel params track hT stopDist e).controller_total k c s t).mono
          (hRelaxes k c s t) }
  obtain ⟨al, hal, δ, hδ, hFlow⟩ := driving_flow params track hBounds
  obtain ⟨τ, hτ, traj, hEvol, hAhead⟩ := hFlow (e - δ)
  let x₀ : Config Unit Decision TrainState := ⟨(), .hold, ⟨e - δ, 0, 0⟩, 0⟩
  have hc : Decision.drive al ∈ SetM.run (m.controller () x₀.command x₀.state x₀.time) :=
    unchecked_drive_mem params () .hold ⟨e - δ, 0, 0⟩ 0 al hal
  have hStep := m.mem_step_of_evolution x₀ (k := ()) (Set.mem_singleton _) hc hτ.1 hτ.2 hEvol
  refine ⟨x₀, initial_rest brakeDist e _ (by rw [hRest]; linarith), _,
    m.mem_program_step (m.mem_program_self x₀) hStep, ?_⟩
  change ¬ 0 < e - (traj τ).p
  linarith

/-! ## Stopping distances at rest -/

/-- The conservative braking distance vanishes at rest. -/
theorem brakeDistConservative_zero (params : Parameters) : brakeDistConservative params 0 = 0 := by
  simp [brakeDistConservative]

/-- The air-brake-aware braking distance from released air brakes vanishes at rest. -/
theorem brakeDistAir_zero (params : Parameters) (track : Track) (hB : Bounds params track) :
    brakeDistAir params 0 0 = 0 := by
  obtain ⟨-, -, -, -, -, -, hb, hmax, hm, -, -⟩ := hB
  have hStop : buildupStoppingTime params 0 0 = 0 := by
    simp [buildupStoppingTime, Real.sqrt_sq hb.le, abs_of_pos hb]
  have hSat : 0 ≤ saturationTime params 0 := by
    simp only [saturationTime, sub_zero]
    exact div_nonneg_of_nonpos hmax.le hm.le
  have hBuildup : buildupTime params 0 0 = 0 := by
    rw [buildupTime, hStop, min_eq_right hSat]
  simp [brakeDistAir, hBuildup]

/-- At rest, the track-aware acceleration bound lies in `(0, amax + ms]`. -/
theorem upperAcceleration_rest (params : Parameters) (track : Track)
    (hT : TrackBounds params track) (p : ℝ) :
    0 < upperAcceleration params track p 0 ∧
      upperAcceleration params track p 0 ≤ params.amax + params.ms := by
  refine ⟨upperAcceleration_pos params track hT p 0 le_rfl, ?_⟩
  have hs := min_le_right
    (track.slope p + baseUpperVelocity params 0 * params.hmax * params.T) params.ms
  have hc := min_le_right
    (track.curve p + baseUpperVelocity params 0 * params.ccft * params.T) 0
  simp only [upperAcceleration, upperSlope, upperCurve]
  linarith

/-- At rest, the slope-and-curve stopping distance is at most the conservative one. -/
theorem stopDistSlope_rest (params : Parameters) (track : Track) (hT : TrackBounds params track)
    (p : ℝ) : stopDistSlope params track p 0 ≤ stopDistConservative params 0 := by
  obtain ⟨hU, hUle⟩ := upperAcceleration_rest params track hT p
  have hT0 := hT.1.2.2.2.2.2.1
  have hb : 0 < params.bmax - params.ms := hT.1.2.2.2.2.2.2.1
  simp only [stopDistSlope, upperDistance, upperVelocity, stopDistConservative,
    brakeDistConservative, baseUpperVelocity, zero_mul, zero_add]
  gcongr

/-- At rest, the air-brake-aware stopping distance is bounded, wherever the train is. -/
theorem stopDistAir_rest (params : Parameters) (track : Track) (hT : TrackBounds params track)
    (p : ℝ) : stopDistAir params track p 0 ≤
      (params.amax + params.ms) / 2 * params.T ^ 2 +
        brakeDistAir params ((params.amax + params.ms) * params.T) 0 := by
  obtain ⟨hU, hUle⟩ := upperAcceleration_rest params track hT p
  obtain ⟨-, -, -, -, -, hT0, hb, hmax, hm, -, -⟩ := hT.1
  have hMono := Braking.air_mono params hb hm hmax
    (show (0 : ℝ) ≤ upperAcceleration params track p 0 * params.T by positivity)
    (show (0 : ℝ) ≤ (params.amax + params.ms) * params.T from
      mul_nonneg (by linarith) hT0.le)
    (mul_le_mul_of_nonneg_right hUle hT0.le)
  simp only [stopDistAir, upperDistance, upperVelocity, zero_mul, zero_add]
  have : upperAcceleration params track p 0 / 2 * params.T ^ 2 ≤
      (params.amax + params.ms) / 2 * params.T ^ 2 := by gcongr
  exact add_le_add this hMono

/-- The guarded Taylor stopping distance is at most the air-brake-aware one. -/
theorem stopDistGuardedTaylor_le (params : Parameters) (track : Track) (p v : ℝ) :
    stopDistGuardedTaylor params track p v ≤ stopDistAir params track p v := by
  unfold stopDistGuardedTaylor
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-! ## Theorem IV.1: the conservative controller -/

/-- Whenever on a run the conservative stopping distance fits, the train can drive with `al`. -/
theorem conservative_canReach_drive (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : Bounds params track) (hGradual : GradualTrack params track) (al : ℝ)
    (hal : -params.bmax ≤ al ∧ al < params.amax) :
    (conservative params track hT e).CanReach
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (condition := fun x => Fits (fun _ v => stopDistConservative params v) e x.state)
      (goal := fun x => x.command = .drive al) :=
  trainModel_canReach_drive params track hT _ e _ al hal _ fun _ => le_rfl

/-- Whenever on a run the train is stopped, it can hold. -/
theorem conservative_canReach_hold (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : Bounds params track) (hGradual : GradualTrack params track) :
    (conservative params track hT e).CanReach
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (condition := fun x => Stopped x.state)
      (goal := fun x => x.command = .hold) :=
  trainModel_canReach_hold params track hT _ e _

/-- Without its stopping-distance test, the conservative controller can drive past `e`. -/
theorem conservative_testNeeded (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : TrackBounds params track) :
    (conservative params track hT e).ControllerNeeded
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (post := fun x => WithinAuthority e x.state)
      (relaxed := uncheckedController params) :=
  trainModel_testNeeded params track hT _ e _ hBounds (brakeDistConservative_zero params)

/-! ## Theorem V.1: the slope-and-curve controller -/

/-- Whenever on a run the slope-and-curve stopping distance fits, the train can drive with
`al`. -/
theorem slope_canReach_drive (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) (al : ℝ) (hal : -params.bmax ≤ al ∧ al < params.amax) :
    (slope params track hT e).CanReach
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (condition := fun x => Fits (stopDistSlope params track) e x.state)
      (goal := fun x => x.command = .drive al) :=
  trainModel_canReach_drive params track hT _ e _ al hal _ (stopDistSlope_rest params track hBounds)

/-- Whenever on a run the train is stopped, it can hold. -/
theorem slope_canReach_hold (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (slope params track hT e).CanReach
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (condition := fun x => Stopped x.state)
      (goal := fun x => x.command = .hold) :=
  trainModel_canReach_hold params track hT _ e _

/-- Without its stopping-distance test, the slope-and-curve controller can drive past `e`. -/
theorem slope_testNeeded (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (slope params track hT e).ControllerNeeded
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (post := fun x => WithinAuthority e x.state)
      (relaxed := uncheckedController params) :=
  trainModel_testNeeded params track hT _ e _ hBounds (brakeDistConservative_zero params)

/-! ## Theorem V.2: the air-brake controller -/

/-- Whenever on a run the air-brake-aware stopping distance fits, the train can drive with
`al`. -/
theorem airBrake_canReach_drive (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : TrackBounds params track) (al : ℝ)
    (hal : -params.bmax ≤ al ∧ al < params.amax) :
    (airBrake params track hT e).CanReach
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (condition := fun x => Fits (stopDistAir params track) e x.state)
      (goal := fun x => x.command = .drive al) :=
  trainModel_canReach_drive params track hT _ e _ al hal _ (stopDistAir_rest params track hBounds)

/-- Whenever on a run the train is stopped, it can hold. -/
theorem airBrake_canReach_hold (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : TrackBounds params track) :
    (airBrake params track hT e).CanReach
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (condition := fun x => Stopped x.state)
      (goal := fun x => x.command = .hold) :=
  trainModel_canReach_hold params track hT _ e _

/-- Without its stopping-distance test, the air-brake controller can drive past `e`. -/
theorem airBrake_testNeeded (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (airBrake params track hT e).ControllerNeeded
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (post := fun x => WithinAuthority e x.state)
      (relaxed := uncheckedController params) :=
  trainModel_testNeeded params track hT _ e _ hBounds (brakeDistAir_zero params track hBounds.1)

/-! ## Theorem V.3: the Taylor controller -/

/-- Whenever on a run the guarded Taylor stopping distance fits, the train can drive with
`al`. -/
theorem taylor_canReach_drive (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) (al : ℝ) (hal : -params.bmax ≤ al ∧ al < params.amax) :
    (taylor params track hT e).CanReach
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (condition := fun x => Fits (stopDistGuardedTaylor params track) e x.state)
      (goal := fun x => x.command = .drive al) :=
  trainModel_canReach_drive params track hT _ e _ al hal _ fun p =>
    (stopDistGuardedTaylor_le params track p 0).trans (stopDistAir_rest params track hBounds p)

/-- Whenever on a run the train is stopped, it can hold. -/
theorem taylor_canReach_hold (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (taylor params track hT e).CanReach
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (condition := fun x => Stopped x.state)
      (goal := fun x => x.command = .hold) :=
  trainModel_canReach_hold params track hT _ e _

/-- Without its stopping-distance test, the Taylor controller can drive past `e`. -/
theorem taylor_testNeeded (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (taylor params track hT e).ControllerNeeded
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (post := fun x => WithinAuthority e x.state)
      (relaxed := uncheckedController params) :=
  trainModel_testNeeded params track hT _ e _ hBounds (brakeDistAir_zero params track hBounds.1)

/-! ## Corollary VI.1: the freight train -/

/-- Whenever on a run the freight train's guarded Taylor stopping distance fits, it can drive
with `al`. -/
theorem freight_canReach_drive (freight : Freight) (params : Parameters) (hT : 0 < params.T)
    (e : ℝ) (hBounds : TrackBounds (freight.parameters params) freight.track) (al : ℝ)
    (hal : -(freight.parameters params).bmax ≤ al ∧ al < (freight.parameters params).amax) :
    (EMSOFT22.Structured.freight freight params hT e).CanReach
      (pre := fun x => Initial (fun v => brakeDistAir (freight.parameters params) v 0) e x.state)
      (condition := fun x =>
        Fits (stopDistGuardedTaylor (freight.parameters params) freight.track) e x.state)
      (goal := fun x => x.command = .drive al) :=
  taylor_canReach_drive (freight.parameters params) freight.track hT e hBounds al hal

/-- Whenever on a run the freight train is stopped, it can hold. -/
theorem freight_canReach_hold (freight : Freight) (params : Parameters) (hT : 0 < params.T)
    (e : ℝ) (hBounds : TrackBounds (freight.parameters params) freight.track) :
    (EMSOFT22.Structured.freight freight params hT e).CanReach
      (pre := fun x => Initial (fun v => brakeDistAir (freight.parameters params) v 0) e x.state)
      (condition := fun x => Stopped x.state)
      (goal := fun x => x.command = .hold) :=
  taylor_canReach_hold (freight.parameters params) freight.track hT e hBounds

/-- Without its stopping-distance test, the freight train's controller can drive past `e`. -/
theorem freight_testNeeded (freight : Freight) (params : Parameters) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds (freight.parameters params) freight.track) :
    (EMSOFT22.Structured.freight freight params hT e).ControllerNeeded
      (pre := fun x => Initial (fun v => brakeDistAir (freight.parameters params) v 0) e x.state)
      (post := fun x => WithinAuthority e x.state)
      (relaxed := uncheckedController (freight.parameters params)) :=
  taylor_testNeeded (freight.parameters params) freight.track hT e hBounds

end

end EMSOFT22.Structured
