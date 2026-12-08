import CPSLib.Examples.FM09.Structured.Proof

/-!
# Roundabout Collision Avoidance Case Study (FM09): proofs of the sanity claims of the hybrid models

This file imports the proofs of the claims of the hybrid models (`Structured/Proof.lean`), for
their invariants, configurations and flows, not a `Challenge.lean`. It proves:
- `ntrm_canReach_roundabout`: from every configuration a roundabout with angular velocity `0`
  can be entered (`stopped_step`).
- `ftrm_canReach_circle`: from a negotiated roundabout the entry reaches the radius at time
  `π / (3|ω|)` (`entryTrajectory`). A head-on start shows that a run reaches a negotiation at
  all (`headOnStart`).
- `ftrm_canReach_free`: from the circle, the exit flies straight apart until the aircraft are
  far apart (`exitTrajectory`).
- `ftrm_farSeparationNeeded`: with separation `p` in `agree`, two aircraft head-on, `2√3/3 · p`
  apart, negotiate the roundabout of radius `p / 3`. Their entry ends on opposite sides of it,
  `2/3 · p` apart (`headOn_entry_dist`).
-/

noncomputable section

open CPSLib
open Std.WP
open scoped RealInnerProductSpace

namespace FM09.Structured

open TwoAircraft

/-! ## Specifications -/

/-- The fleet flies a roundabout. -/
def InRoundabout (n : ℕ) : Config (TurnRates n) NtrmAdvisory (xd n) → Prop
  | ⟨_, .roundabout _ _, _, _⟩ => True
  | ⟨_, .free, _, _⟩ => False

/-- The controller can negotiate a roundabout: in free flight or in the exit, some roundabout
passes the tests of `agree` (`agreeFtrm`). -/
def CanNegotiate (p : ℝ) : Config (TurnRates 2) FtrmAdvisory (xd 2) → Prop
  | ⟨_, .free _, (x, d), _⟩ => (SetM.run (agreeFtrm p x d)).Nonempty
  | ⟨_, .exit _, (x, d), _⟩ => (SetM.run (agreeFtrm p x d)).Nonempty
  | ⟨_, .entry _, _, _⟩ => False
  | ⟨_, .circle _, _, _⟩ => False

/-- The aircraft fly free. -/
def InFree : Config (TurnRates 2) FtrmAdvisory (xd 2) → Prop
  | ⟨_, .free _, _, _⟩ => True
  | ⟨_, .entry _, _, _⟩ => False
  | ⟨_, .circle _, _, _⟩ => False
  | ⟨_, .exit _, _, _⟩ => False

/-- The aircraft circle the roundabout. -/
def InCircle : Config (TurnRates 2) FtrmAdvisory (xd 2) → Prop
  | ⟨_, .circle _, _, _⟩ => True
  | ⟨_, .free _, _, _⟩ => False
  | ⟨_, .entry _, _, _⟩ => False
  | ⟨_, .exit _, _, _⟩ => False

/-! ## A relaxed controller -/

/-- `negotiate` with separation `p` in place of far separation in the tests of `agree`. -/
def negotiateNear (p : ℝ) (x d : Fin 2 → Vec2) : SetM FtrmAdvisory := do
  let c ← choose Vec2
  let r ← chooseFrom {r : ℝ | r > 0}
  ensure (ConditionC r c x d)
  unless SeparatedMany p x do abort
  let ω ← choose ℝ
  unless ∀ i, (r * ω) ^ 2 = ‖d i‖ ^ 2 do abort
  return .entry ⟨ω, r, c⟩

/-- FTRM's controller, which may also negotiate a roundabout with separation `p` only
(`negotiateNear`), wherever FTRM negotiates. -/
def nearController (p : ℝ) : Controller (TurnRates 2) (xd 2) FtrmAdvisory :=
  fun k advisory s t =>
    (ftrm p).controller k advisory s t
      <|>
    match advisory, s with
      | .free _, (x, d) => negotiateNear p x d
      | .exit _, (x, d) => negotiateNear p x d
      | .entry _, _ => abort
      | .circle _, _ => abort

/-! ## NTRM: the roundabout can be reached -/

theorem ntrm_canReach_roundabout (p : ℝ) (n : ℕ) :
    (ntrm p n).CanReach (Separation n p) (fun _ => True) (InRoundabout n) where
  reaches _ _ y _ _ := by
    obtain ⟨⟨k, c, s, t⟩, hz, hRound, _⟩ := stopped_step p n y le_rfl
    refine ⟨_, (ntrm p n).mem_program_step ((ntrm p n).mem_program_self y) hz, ?_⟩
    cases hRound
    trivial
  occurs :=
    ⟨⟨fun _ => 0, .free, (row n p, fun _ => 0), 0⟩, row_separated n p, _,
      (ntrm p n).mem_program_self _, trivial⟩


/-! ## FTRM: the guarded decisions can be taken -/

/-- The entry of both aircraft at the turn rate `-ω`, explicitly (Fig. 10, `entry`). -/
def entryTrajectory (ω : ℝ) (x d : Fin 2 → Vec2) (t : ℝ) : xd 2 :=
  (fun i => x i + displacement (-ω) t (d i), fun i => rotate (-ω) t (d i))

theorem entryTrajectory_evolution (ω : ℝ) (hω : ω ≠ 0) (x d : Fin 2 → Vec2) (T : ℝ) :
    IsEvolution (entryTrajectory ω x d)
      (Evolvable.denotation (flightQODE (fun _ : Fin 2 => -ω))) (fun _ => True) (x, d) T := by
  refine ⟨?_, fun _ _ => trivial, fun t _ => ?_⟩
  · simp [entryTrajectory, displacement, rotate]
  · have hx : HasDerivAt (fun τ => fun i => x i + displacement (-ω) τ (d i))
        (fun i => rotate (-ω) t (d i)) t :=
      hasDerivAt_pi.mpr fun i =>
        (hasDerivAt_displacement (-ω) t (d i) (neg_ne_zero.mpr hω)).const_add _
    have hd : HasDerivAt (fun τ => fun i => rotate (-ω) τ (d i))
        (fun i => (-ω) • perp (rotate (-ω) t (d i))) t :=
      hasDerivAt_pi.mpr fun i => hasDerivAt_rotate (-ω) t (d i)
    exact (hx.prodMk hd).hasDerivWithinAt

/-- After a turn of `π / 3`, the entry of a negotiated roundabout reaches it (Eq. (5)). -/
theorem entryTrajectory_radius {ω r : ℝ} {c : Vec2} {x d : Fin 2 → Vec2} (hω : ω ≠ 0)
    (hr : 0 < r) (hC : ConditionC r c x d) (hs : ∀ i, (r * ω) ^ 2 = ‖d i‖ ^ 2) (i : Fin 2) :
    ‖(entryTrajectory ω x d (Real.pi / 3 / |ω|)).1 i - c‖ ^ 2 = r ^ 2 := by
  change ‖x i + displacement (-ω) (Real.pi / 3 / |ω|) (d i) - c‖ ^ 2 = r ^ 2
  rw [entry_motion_norm_sq r ω _ (x i) (d i) c hω (hC i).1 (hC i).2
    (speed_radius r ω (d i) hr.le (hs i))]
  have hangle : |ω| * (Real.pi / 3 / |ω|) = Real.pi / 3 := by
    field_simp [abs_ne_zero.mpr hω]
  rw [hangle, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination (-r ^ 2) * h3

/-- A cycle in which the controller keeps the state still: it decides `a` and the flow takes no
time. -/
theorem instant_step (p : ℝ) (y : Config (TurnRates 2) FtrmAdvisory (xd 2)) {a : FtrmAdvisory}
    (ha : a ∈ SetM.run ((ftrm p).controller y.context y.command y.state y.time))
    (hdom : (ftrm p).constraints () y.context a y.state 0) :
    ⟨y.context, a, y.state, y.time + 0⟩ ∈ SetM.run ((ftrm p).step y) :=
  (ftrm p).mem_step_of_evolution y (k := y.context) (c := a) mem_choose ha le_rfl ()
    (traj := fun _ => y.state) ⟨rfl, fun _ _ => trivial, Evolvable.zero_duration _ _⟩
    (fun t ht => by
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      exact hdom)

/-- Whenever a roundabout can be negotiated, the run can go on through the entry and its radius
test to the circle. -/
theorem negotiation_reaches_circle (p : ℝ) (hp : 0 < p)
    (y : Config (TurnRates 2) FtrmAdvisory (xd 2)) (hy : CanNegotiate p y) :
    ∃ z ∈ SetM.run ((ftrm p).program y), InCircle z := by
  obtain ⟨k, a, ⟨x, d⟩, t⟩ := y
  have hneg : ∃ ω c r, (ω, c, r) ∈ SetM.run (agreeFtrm p x d) ∧
      FtrmAdvisory.entry ⟨ω, r, c⟩ ∈ SetM.run ((ftrm p).controller k a (x, d) t) := by
    have hmem : ∀ {ω r : ℝ} {c : Vec2}, (ω, c, r) ∈ SetM.run (agreeFtrm p x d) →
        FtrmAdvisory.entry ⟨ω, r, c⟩ ∈ SetM.run (negotiate p x d) :=
      fun hag => mem_run_bind_of hag ((mem_run_pure _ _).mpr rfl)
    rcases a with r | _ | _ | _
    · obtain ⟨⟨ω, c, r'⟩, hag⟩ := hy
      exact ⟨ω, c, r', hag, mem_orElse_right (hmem hag)⟩
    · exact hy.elim
    · exact hy.elim
    · obtain ⟨⟨ω, c, r'⟩, hag⟩ := hy
      exact ⟨ω, c, r', hag, mem_orElse_right (mem_orElse_left (hmem hag))⟩
  obtain ⟨ω, c, r, hag, hctrl⟩ := hneg
  obtain ⟨hr, hC, hfar, hs⟩ := negotiated_of_agree hag
  have hω : ω ≠ 0 := (entryGeometry_of_negotiated hp.le ⟨hr, hC, hfar, hs⟩).2.1
  have hT : 0 ≤ Real.pi / 3 / |ω| := by positivity
  have hstep₁ := (ftrm p).mem_step_of_evolution ⟨k, a, (x, d), t⟩ (k := k)
    (c := .entry ⟨ω, r, c⟩) mem_choose hctrl hT ()
    (entryTrajectory_evolution ω hω x d _) (fun _ _ => trivial)
  have hrad := entryTrajectory_radius hω hr hC hs
  have hctrl₂ : FtrmAdvisory.circle ⟨ω, r, c⟩ ∈ SetM.run ((ftrm p).controller k
      (.entry ⟨ω, r, c⟩) (entryTrajectory ω x d (Real.pi / 3 / |ω|)) (t + Real.pi / 3 / |ω|)) := by
    apply mem_orElse_right
    simp only [nextPhase]
    rw [ite_eq_left hrad]
    exact (mem_run_pure _ _).mpr rfl
  have hstep₂ := instant_step p ⟨k, .entry ⟨ω, r, c⟩, entryTrajectory ω x d (Real.pi / 3 / |ω|),
    t + Real.pi / 3 / |ω|⟩ hctrl₂ trivial
  exact ⟨_, (ftrm p).mem_program_step ((ftrm p).mem_program_step
    ((ftrm p).mem_program_self _) hstep₁) hstep₂, trivial⟩

/-- Two aircraft head-on towards the origin, `√3 * R` away from it at speed `R`. -/
def headOn (R : ℝ) : xd 2 :=
  (![!₂[-(√3 * R), 0], !₂[√3 * R, 0] ], ![!₂[R, 0], !₂[-R, 0] ])

/-- Head-on aircraft meet the entry geometry of the roundabout of radius `R` around the origin
(Eq. (9)). -/
theorem headOn_conditionC {R : ℝ} (hR : 0 ≤ R) : ConditionC R 0 (headOn R).1 (headOn R).2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro i
  refine ⟨?_, √3, Real.sqrt_nonneg 3, ?_⟩
  · rw [sub_zero]
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    fin_cases i <;> simp [headOn, norm_vec2_sq, mul_pow, h3]
  · ext j
    fin_cases i <;> fin_cases j <;> simp [headOn]

theorem headOn_dist (R : ℝ) : ‖(headOn R).1 0 - (headOn R).1 1‖ ^ 2 = 12 * R ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : (headOn R).1 0 - (headOn R).1 1 = !₂[-(2 * (√3 * R)), 0] := by
    ext j
    fin_cases j
    · simp [headOn]
      ring
    · simp [headOn]
  rw [this, norm_vec2_sq]
  linear_combination (4 * R ^ 2) * h3

/-- Head-on aircraft fly at the speed of the roundabout of radius `R` with angular velocity `1`. -/
theorem headOn_speed (R : ℝ) : ∀ i, (R * 1) ^ 2 = ‖(headOn R).2 i‖ ^ 2 := by
  intro i
  fin_cases i <;> simp [headOn, norm_vec2_sq]

/-- A roundabout of radius `4 * p` around the origin can be negotiated head-on (Eq. (9)): the
aircraft are far apart since `π < 3.15`. -/
theorem headOn_negotiable (p : ℝ) (hp : 0 < p) :
    ((1 : ℝ), (0 : Vec2), 4 * p) ∈
      SetM.run (agreeFtrm p (headOn (4 * p)).1 (headOn (4 * p)).2) := by
  have hfar : SeparatedMany (far p (4 * p)) (headOn (4 * p)).1 := by
    apply separatedMany_two
    change far p (4 * p) ^ 2 ≤ _
    rw [headOn_dist, far, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpi := Real.pi_lt_d2
    have hbound : p + 2 / 3 * Real.pi * (4 * p) ≤ 9.4 * p := by nlinarith
    have hnonneg : 0 ≤ p + 2 / 3 * Real.pi * (4 * p) := by positivity
    nlinarith [mul_self_le_mul_self hnonneg hbound]
  simp only [agreeFtrm, mem_run_bind]
  refine ⟨0, mem_choose, 4 * p, by change 4 * p > 0; positivity, (),
    headOn_conditionC (by positivity), ?_⟩
  rw [ite_eq_left hfar, mem_run_bind]
  refine ⟨1, mem_choose, ?_⟩
  rw [ite_eq_left (headOn_speed _)]
  exact (mem_run_pure _ _).mpr rfl

/-- FTRM's start in free flight from `headOn`. -/
def headOnStart (p : ℝ) : Config (TurnRates 2) FtrmAdvisory (xd 2) :=
  ⟨fun _ => 0, .free 0, headOn (4 * p), 0⟩

theorem headOnStart_start (p : ℝ) (hp : 0 < p) : FtrmStart p (headOnStart p) := by
  obtain ⟨-, -, hfar, -⟩ := negotiated_of_agree (headOn_negotiable p hp)
  exact ⟨le_rfl, fun i j hij => separated_of_far p (4 * p) _ _ hp.le (by positivity)
    (hfar i j hij)⟩

theorem ftrm_canReach_circle (p : ℝ) (hp : 0 < p) :
    (ftrm p).CanReach (FtrmStart p) (CanNegotiate p) InCircle :=
  HybridModel.CanReach.of_everywhere (negotiation_reaches_circle p hp)
    ⟨headOnStart p, headOnStart_start p hp, headOnStart p, (ftrm p).mem_program_self _,
      ⟨_, headOn_negotiable p hp⟩⟩

/-- The exit of both aircraft, straight on (Fig. 10, `exit`). -/
def exitTrajectory (x d : Fin 2 → Vec2) (t : ℝ) : xd 2 := (fun i => x i + t • d i, d)

theorem exitTrajectory_evolution (x d : Fin 2 → Vec2) (T : ℝ) :
    IsEvolution (exitTrajectory x d)
      (Evolvable.denotation (flightQODE (fun _ : Fin 2 => 0))) (fun _ => True) (x, d) T := by
  refine ⟨by simp [exitTrajectory], fun _ _ => trivial, fun t _ => ?_⟩
  have hx : HasDerivAt (fun τ => fun i => x i + τ • d i) d t :=
    hasDerivAt_pi.mpr fun i => by
      simpa using ((hasDerivAt_id t).smul_const (d i)).const_add (x i)
  have hd : HasDerivAt (fun _ : ℝ => d) (fun i => (0 : ℝ) • perp (d i)) t :=
    hasDerivAt_pi.mpr fun i => by simpa using hasDerivAt_const t (d i)
  exact (hx.prodMk hd).hasDerivWithinAt

/-- Whenever the aircraft circle, the run can go on through the exit and its test of far
separation to free flight: the exit's velocities differ, so the aircraft get far apart. -/
theorem circle_reaches_free (p : ℝ) (hp : 0 < p) (y : Config (TurnRates 2) FtrmAdvisory (xd 2))
    (hinv : FtrmInv p y.command y.state) (hy : InCircle y) :
    ∃ z ∈ SetM.run ((ftrm p).program y), InFree z := by
  obtain ⟨k, a, ⟨x, d⟩, t⟩ := y
  rcases a with _ | _ | ⟨ω, r, c⟩ | _
  · exact hy.elim
  · exact hy.elim
  swap
  · exact hy.elim
  obtain ⟨hr, hω, hR, hsep⟩ := hinv
  have hrel := R_relative ω c (x 0) (d 0) (x 1) (d 1) ⟨hR 0, hR 1⟩
  have hgap : p ^ 2 ≤ ‖x 0 - x 1‖ ^ 2 := hsep 0 1 (by decide)
  have hdist : 0 < ‖x 0 - x 1‖ := by
    by_contra h0
    have : ‖x 0 - x 1‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [this] at hgap
    nlinarith
  have hvel : 0 < ‖d 0 - d 1‖ := by
    rw [hrel, norm_smul, norm_perp, Real.norm_eq_abs]
    exact mul_pos (abs_pos.mpr hω) hdist
  have hfar0 : 0 ≤ far p r := by unfold far; positivity
  set T := far p r / ‖d 0 - d 1‖ with hTdef
  have hT : 0 ≤ T := by positivity
  have hfar : SeparatedMany (far p r) (exitTrajectory x d T).1 := by
    apply separatedMany_two
    change far p r ^ 2 ≤ ‖(x 0 + T • d 0) - (x 1 + T • d 1)‖ ^ 2
    have hdiff : (x 0 + T • d 0) - (x 1 + T • d 1) = (x 0 - x 1) + T • (d 0 - d 1) := by
      rw [smul_sub]
      abel
    have horth : ⟪x 0 - x 1, d 0 - d 1⟫ = 0 := by
      rw [hrel, real_inner_smul_right, inner_perp_self, mul_zero]
    have hTv : T * ‖d 0 - d 1‖ = far p r := div_mul_cancel₀ _ hvel.ne'
    rw [hdiff, norm_add_sq_real, real_inner_smul_right, horth, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hT, hTv]
    nlinarith [sq_nonneg ‖x 0 - x 1‖]
  have hstep₁ := (ftrm p).mem_step_of_evolution ⟨k, .circle ⟨ω, r, c⟩, (x, d), t⟩ (k := k)
    (c := .exit ⟨ω, r, c⟩) mem_choose (mem_orElse_right ((mem_run_pure _ _).mpr rfl)) hT ()
    (exitTrajectory_evolution x d T) (fun _ _ => trivial)
  have hctrl₂ : FtrmAdvisory.free r ∈ SetM.run ((ftrm p).controller k
      (.exit ⟨ω, r, c⟩) (exitTrajectory x d T) (t + T)) := by
    apply mem_orElse_right
    apply mem_orElse_right
    change FtrmAdvisory.free r ∈ SetM.run (do
      unless SeparatedMany (far p r) (exitTrajectory x d T).1 do abort
      return .free r)
    rw [ite_eq_left hfar]
    exact (mem_run_pure _ _).mpr rfl
  have hstep₂ := instant_step p ⟨k, .exit ⟨ω, r, c⟩, exitTrajectory x d T, t + T⟩ hctrl₂ hfar
  exact ⟨_, (ftrm p).mem_program_step ((ftrm p).mem_program_step
    ((ftrm p).mem_program_self _) hstep₁) hstep₂, trivial⟩

theorem ftrm_canReach_free (p : ℝ) (hp : 0 < p) :
    (ftrm p).CanReach (FtrmStart p) InCircle InFree where
  reaches x hx y hy hcircle :=
    circle_reaches_free p hp y ((ftrm_safety p hp).ensures x (ftrmInv_of_start hx) y hy) hcircle
  occurs := (ftrm_canReach_circle p hp).exists_run

/-! ## FTRM: far separation is needed -/

theorem perp_neg (v : Vec2) : perp (-v) = -perp v := by
  ext i
  fin_cases i <;> simp [perp]

theorem displacement_neg (κ t : ℝ) (v : Vec2) :
    displacement κ t (-v) = -displacement κ t v := by
  simp only [displacement, perp_neg, smul_neg, neg_add]

/-- After their entry, head-on aircraft are on opposite sides of the roundabout, `2 * R` apart. -/
theorem headOn_entry_dist {R : ℝ} (hR : 0 < R) :
    ‖(entryTrajectory 1 (headOn R).1 (headOn R).2 (Real.pi / 3 / |1|)).1 0 -
      (entryTrajectory 1 (headOn R).1 (headOn R).2 (Real.pi / 3 / |1|)).1 1‖ ^ 2 =
        4 * R ^ 2 := by
  set T := Real.pi / 3 / |(1 : ℝ)|
  have hx : (headOn R).1 1 = -(headOn R).1 0 := by
    ext j
    fin_cases j <;> simp [headOn]
  have hd : (headOn R).2 1 = -(headOn R).2 0 := by
    ext j
    fin_cases j <;> simp [headOn]
  have hsym : (entryTrajectory 1 (headOn R).1 (headOn R).2 T).1 1 =
      -(entryTrajectory 1 (headOn R).1 (headOn R).2 T).1 0 := by
    change (headOn R).1 1 + displacement (-1) T ((headOn R).2 1) =
      -((headOn R).1 0 + displacement (-1) T ((headOn R).2 0))
    rw [hx, hd, displacement_neg, neg_add]
  have hrad := entryTrajectory_radius one_ne_zero hR (headOn_conditionC hR.le) (headOn_speed R) 0
  rw [sub_zero] at hrad
  rw [hsym, sub_neg_eq_add, ← two_smul ℝ, norm_smul, mul_pow, hrad]
  norm_num

/-- With separation `p` in `agree`, head-on aircraft `p` apart can negotiate the roundabout of
radius `R` around the origin. -/
theorem headOn_nearNegotiable {p R : ℝ} (hR : 0 < R) (hsep : p ^ 2 ≤ 12 * R ^ 2) :
    FtrmAdvisory.entry ⟨1, R, 0⟩ ∈ SetM.run (negotiateNear p (headOn R).1 (headOn R).2) := by
  have hsepM : SeparatedMany p (headOn R).1 := by
    apply separatedMany_two
    change p ^ 2 ≤ _
    rw [headOn_dist]
    exact hsep
  simp only [negotiateNear, mem_run_bind]
  refine ⟨0, mem_choose, R, by change R > 0; exact hR, (), headOn_conditionC hR.le, ?_⟩
  rw [ite_eq_left hsepM, mem_run_bind]
  refine ⟨1, mem_choose, ?_⟩
  rw [ite_eq_left (headOn_speed R)]
  exact (mem_run_pure _ _).mpr rfl

/-- Head-on aircraft at distance `2 * √3 * (p / 3)`, more than `p`, in free flight. -/
def nearStart (p : ℝ) : Config (TurnRates 2) FtrmAdvisory (xd 2) :=
  ⟨fun _ => 0, .free 0, headOn (p / 3), 0⟩

theorem ftrm_farSeparationNeeded (p : ℝ) (hp : 0 < p) :
    (ftrm p).ControllerNeeded (FtrmStart p) (Separation 2 p) (nearController p) := by
  have hRelaxes : ∀ k c s t, SetM.run ((ftrm p).controller k c s t) ⊆
      SetM.run (nearController p k c s t) := fun _ _ _ _ _ hc => mem_orElse_left hc
  refine ⟨hRelaxes, ?_⟩
  let m : TriggeredModel ftrmPlant Unit := { ftrm p with
    controller := nearController p
    controller_total := fun k c s t =>
      ((ftrm p).controller_total k c s t).mono (hRelaxes k c s t) }
  have hR : 0 < p / 3 := by positivity
  have hsep : p ^ 2 ≤ 12 * (p / 3) ^ 2 := by nlinarith
  have hc : FtrmAdvisory.entry ⟨1, p / 3, 0⟩ ∈
      SetM.run (nearController p (fun _ => 0) (.free 0) (headOn (p / 3)) 0) :=
    mem_orElse_right (headOn_nearNegotiable hR hsep)
  have hT : 0 ≤ Real.pi / 3 / |(1 : ℝ)| := by positivity
  have hStep := m.mem_step_of_evolution (nearStart p) (k := fun _ => 0)
    (c := .entry ⟨1, p / 3, 0⟩) mem_choose hc hT ()
    (entryTrajectory_evolution 1 one_ne_zero _ _ _) (fun _ _ => trivial)
  refine ⟨nearStart p, ⟨le_rfl, separatedMany_two ?_⟩, _,
    m.mem_program_step (m.mem_program_self _) hStep, ?_⟩
  · change p ^ 2 ≤ ‖(headOn (p / 3)).1 0 - (headOn (p / 3)).1 1‖ ^ 2
    rw [headOn_dist]
    exact hsep
  · intro hsafe
    have hmany : SeparatedMany p (entryTrajectory 1 (headOn (p / 3)).1 (headOn (p / 3)).2
        (Real.pi / 3 / |1|)).1 := hsafe
    have h01 : p ^ 2 ≤ _ := hmany 0 1 (by decide)
    rw [headOn_entry_dist hR] at h01
    nlinarith

end FM09.Structured
