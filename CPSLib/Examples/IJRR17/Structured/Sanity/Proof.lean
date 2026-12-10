import CPSLib.Examples.IJRR17.Structured.Proof

/-!
# Ground-Robot Obstacle Avoidance and Navigation (IJRR17): proofs of the sanity claims

This file imports the proofs of the claims of the hybrid models (`Structured/Proof.lean`), for
their trajectories, invariants and controller lemmas, not a `Challenge.lean`.

- Reachability, from every reachable configuration, not only from the initial ones:
  - `waypoint_canReach`: a stopped robot accelerates once, then coasts into the waypoint region
    (`waypoint_coast`);
  - `intersection_canReach`: the robot coasts, brakes or waits until the obstacle has passed
    (`intersection_wait`), then accelerates fully across (`intersection_accelerate`).
- The tests are needed (`*_testNeeded`), each against the controller without any test:
  - Models 2--4 and 7--11: from rest, the controller accelerates fully on a straight curve and
    takes as obstacle point the place where the robot will be one period later
    (`unchecked_counterexample`). The robot arrives there moving.
  - Model 6 does the same with a visible obstacle point. In Model 12 a tracked obstacle stands at
    that place from the start.
  - Model 13: accelerating fully for enough cycles drives past the far boundary of the waypoint
    region (`waypointRelaxed_run`).
  - Model 14: the robot rests `A·ε²/2` before the intersection and the obstacle drives towards it
    at speed `Vmin`, `Vmin·ε` before it. One period of full acceleration brings both to the
    intersection at the same time.
-/

noncomputable section

open CPSLib
open Std.WP

namespace IJRR17.Structured

/-! ## Specifications -/

/-- The robot is past the near boundary of the waypoint region. -/
def PastNearBoundary (g Δg : ℝ) : Line → Prop
  | { pos, .. } => g - Δg < pos

/-- The robot is past the intersection. -/
def Crossed : Crossing → Prop
  | { pos, .. } => 0 < pos

/-! ## The controllers without their tests -/

/-- Model 1 without its clearance test: brake, remain stopped, or take any new curve with an
acceleration from `drive`, for any obstacle point. Nothing is measured. -/
def uncheckedController (b Ω : ℝ) (drive : SetM ℝ) (c : Command) (s : Scene) :
    SetM Command :=
  let { speed, ω, posObs, .. } := s
  -- Brake on the current curve.
  (do
    return { a := -b, ω, r := c.r, posObs })
    <|>
  -- Remain stopped, without turning.
  (do
    unless speed = 0 do abort
    return { a := 0, ω := 0, r := c.r, posObs })
    <|>
  -- Choose any acceleration from `drive`, any curve and any obstacle point.
  (do
    let a ← drive
    let ω ← chooseFrom {ω : ℝ | -Ω ≤ ω ∧ ω ≤ Ω}
    let r ← chooseFrom {r : ℝ | r ≠ 0 ∧ r * ω = speed}
    let posObs ← choose Vec2
    return { a, ω, r, posObs })

/-- Model 6 without its tests: a new curve may take any obstacle point, visible or not, whatever
the arc it leaves visible. -/
def orientationUnchecked (A b Ω : ℝ) (c : OrientationCommand) (s : OrientationScene) :
    SetM OrientationCommand :=
  let { speed, ω, posObs, β, .. } := s
  -- Brake on the current curve.
  (do
    return { a := -b, ω, r := c.r, posObs, β, visible := c.visible })
    <|>
  -- Remain stopped, without turning.
  (do
    unless speed = 0 do abort
    return { a := 0, ω := 0, r := c.r, posObs, β, visible := c.visible })
    <|>
  -- Choose any new curve and any obstacle point.
  (do
    let visible ← choose Bool
    let ω ← chooseFrom {ω : ℝ | -Ω ≤ ω ∧ ω ≤ Ω}
    let r ← chooseFrom {r : ℝ | r ≠ 0 ∧ r * ω = speed}
    let posObs ← choose Vec2
    return { a := A, ω, r, posObs, β := 0, visible })

/-- Model 12 without its clearance test. -/
def nobsUnchecked (A b Ω : ℝ) (c : NobsCommand)
    (s : Robot × (Obstacle → Vec2)) : SetM NobsCommand :=
  let ({ speed, ω, .. }, _) := s
  -- Brake on the current curve.
  (do
    return { a := -b, ω, r := c.r })
    <|>
  -- Remain stopped, without turning.
  (do
    unless speed = 0 do abort
    return { a := 0, ω := 0, r := c.r })
    <|>
  -- Choose any acceleration in `[-b, A]` and any curve.
  (do
    let a ← chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ A}
    let ω ← chooseFrom {ω : ℝ | -Ω ≤ ω ∧ ω ≤ Ω}
    let r ← chooseFrom {r : ℝ | r ≠ 0 ∧ r * ω = speed}
    return { a, ω, r })

/-- Any acceleration within the actuator's bounds `[-b, A]`: the controllers of Models 13 and 14
without their tests. -/
def anyAcceleration (A b : ℝ) : SetM ℝ :=
  chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ A}

/-! ## Model 13: the waypoint region can be reached -/

theorem waypointController_approach {A b g Δg Vg : ℝ} {ε : PosReal} {s : Line} {a : ℝ}
    (hp : s.pos ≤ g - Δg) (hs : s.speed ≤ Vg) (hb : -b ≤ a) (hV : a ≤ (Vg - s.speed) / ε)
    (hA : a ≤ A) : a ∈ SetM.run (waypointController A b g Δg Vg ε s) := by
  obtain ⟨pos, speed⟩ := s
  dsimp only at hp hs hV
  simp only [waypointController, mem_run_orElse, mem_run_bind, mem_run_pure, mem_run_ite,
    mem_run_abort, mem_run_chooseFrom]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hp, hs⟩, hb, hV, hA⟩)))

/-- From a moving robot within the speed limit before the waypoint region, coasting reaches the
region after `n` cycles if `n` cycles of travel cover the distance. -/
theorem waypoint_coast (A b g Δg Vg : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (n : ℕ) :
    ∀ x : Config Unit ℝ Line, 0 < x.state.speed → x.state.speed ≤ Vg →
      g - Δg < x.state.pos + n * (x.state.speed * ε) →
        ∃ z ∈ SetM.run ((waypoint A b g Δg Vg ε).program x), PastNearBoundary g Δg z.state := by
  induction n with
  | zero =>
    intro x _ _ hp
    simp only [Nat.cast_zero, zero_mul, add_zero] at hp
    exact ⟨x, (waypoint A b g Δg Vg ε).mem_program_self x, hp⟩
  | succ n ih =>
    intro x hs hsV hp
    by_cases hdone : g - Δg < x.state.pos
    · exact ⟨x, (waypoint A b g Δg Vg ε).mem_program_self x, hdone⟩
    · have hc : (0 : ℝ) ∈ SetM.run (waypointController A b g Δg Vg ε x.state) :=
        waypointController_approach (le_of_not_gt hdone) hsV (by linarith)
          (div_nonneg (sub_nonneg.mpr hsV) ε.2.le) hA
      have hstep := waypoint_step_mem A b g Δg Vg ε x 0 hc ε ε.2.le le_rfl
        (fun t _ => by simp; linarith)
      obtain ⟨z, hz, hzp⟩ := ih ⟨x.context, 0, lineTraj 0 x.state ε, x.time + ε⟩
        (by simpa [lineTraj] using hs) (by simpa [lineTraj] using hsV)
        (by simp only [lineTraj]; push_cast at hp; linarith)
      exact ⟨z, (waypoint A b g Δg Vg ε).mem_program_trans
        ((waypoint A b g Δg Vg ε).mem_program_step
          ((waypoint A b g Δg Vg ε).mem_program_self x) hstep) hz, hzp⟩

/-- Journal Theorem 11 / archive "Theorem 11: Reach waypoint", liveness: whenever on a run, the
robot can still go on to the waypoint region. -/
theorem waypoint_canReach (A b g Δg Vg : ℝ) (ε : PosReal) (hBounds : WaypointBounds A b ε Δg Vg) :
    (waypoint A b g Δg Vg ε).CanReach
      (pre := fun x => BeforeWaypoint g Δg x.state)
      (condition := fun _ => True)
      (goal := fun x => PastNearBoundary g Δg x.state) where
  reaches x hx y hy _ := by
    obtain ⟨hA, hb, hε, hVg, hΔg⟩ := hBounds
    have hinv := (waypoint_safety A b g Δg Vg ε ⟨hA, hb, hε, hVg, hΔg⟩).ensures x
      (waypoint_initial_inv ⟨hA, hb, hε, hVg, hΔg⟩ hx) y hy
    have hs0 : 0 ≤ y.state.speed := by
      obtain ⟨k, c, ⟨pos, speed⟩, t⟩ := y
      exact hinv.1
    have hsV : y.state.speed ≤ Vg := by
      obtain ⟨k, c, ⟨pos, speed⟩, t⟩ := y
      exact hinv.2.1
    by_cases hdone : g - Δg < y.state.pos
    · exact ⟨y, (waypoint A b g Δg Vg ε).mem_program_self y, hdone⟩
    have hsε : ∀ v : ℝ, 0 < v → ∃ n : ℕ, g - Δg < y.state.pos + n * (v * ε) := fun v hv => by
      obtain ⟨n, hn⟩ := exists_nat_gt ((g - Δg - y.state.pos) / (v * ε))
      exact ⟨n, by have := (div_lt_iff₀ (mul_pos hv hε)).mp hn; linarith⟩
    by_cases h0 : y.state.speed = 0
    · -- Accelerate fully for one cycle, then coast.
      have hAε : A * ε ≤ Vg := by nlinarith
      have hc : A ∈ SetM.run (waypointController A b g Δg Vg ε y.state) :=
        waypointController_approach (le_of_not_gt hdone) hsV (by linarith)
          ((le_div_iff₀ hε).mpr (by rw [h0]; linarith)) le_rfl
      have hstep := waypoint_step_mem A b g Δg Vg ε y A hc ε hε.le le_rfl
        (fun t ht => by rw [h0]; nlinarith [ht.1])
      obtain ⟨n, hn⟩ := hsε (A * ε) (mul_pos hA hε)
      obtain ⟨z, hz, hzp⟩ := waypoint_coast A b g Δg Vg ε hA.le hb n
        ⟨y.context, A, lineTraj A y.state ε, y.time + ε⟩
        (by simp only [lineTraj, h0]; positivity) (by simp only [lineTraj, h0]; linarith)
        (by
          simp only [lineTraj, h0]
          have : 0 ≤ A / 2 * (ε : ℝ) ^ 2 := by positivity
          nlinarith)
      exact ⟨z, (waypoint A b g Δg Vg ε).mem_program_trans
        ((waypoint A b g Δg Vg ε).mem_program_step
          ((waypoint A b g Δg Vg ε).mem_program_self y) hstep) hz, hzp⟩
    · obtain ⟨n, hn⟩ := hsε y.state.speed (lt_of_le_of_ne hs0 (Ne.symm h0))
      exact waypoint_coast A b g Δg Vg ε hA.le hb n y (lt_of_le_of_ne hs0 (Ne.symm h0)) hsV hn
  occurs := ⟨⟨(), 0, ⟨g - Δg - 1, 0⟩, 0⟩, ⟨rfl, by linarith⟩, _,
    (waypoint A b g Δg Vg ε).mem_program_self _, trivial⟩

/-! ## Model 14: the intersection can be crossed -/

/-- A run that goes on from the end of one cycle is a run from its start. -/
theorem exists_program_of_step {K S C D : Type} {plant : Plant S C K D} (h : HybridModel plant)
    {x y : Config K C S} (hy : y ∈ SetM.run (h.step x)) {goal : Config K C S → Prop}
    (hz : ∃ z ∈ SetM.run (h.program y), goal z) : ∃ z ∈ SetM.run (h.program x), goal z :=
  let ⟨z, hz, hg⟩ := hz
  ⟨z, h.mem_program_trans (h.mem_program_step (h.mem_program_self x) hy) hz, hg⟩

/-- After either vehicle has passed, every acceleration in `[-b, A]` is allowed. -/
theorem crossingController_after {A b Vmin : ℝ} {ε : PosReal} {s : Crossing} {a : ℝ}
    (h : AfterX s.pos s.posObs) (ha : -b ≤ a ∧ a ≤ A) :
    a ∈ SetM.run (crossingController A b Vmin ε s) := by
  obtain ⟨pos, speed, posObs, vObs⟩ := s
  dsimp only at h
  simp [crossingController, h, ha]

/-- A stopped robot can always remain stopped. -/
theorem crossingController_stopped {A b Vmin : ℝ} {ε : PosReal} {s : Crossing} (hA : 0 ≤ A)
    (hb : 0 ≤ b) (h0 : s.speed = 0) : (0 : ℝ) ∈ SetM.run (crossingController A b Vmin ε s) := by
  rcases crossingController_coast_or_brake (Vmin := Vmin) (ε := ε) (s := s) hA hb with h | ⟨h, -⟩
  · exact h
  · exact absurd h0 h

/-- After the obstacle has passed, accelerating fully crosses the intersection within `n`
cycles if they cover the distance. -/
theorem intersection_accelerate (A b Vmin : ℝ) (ε : PosReal) (hA : 0 < A) (hb : 0 < b)
    (hVmin : 0 < Vmin) (n : ℕ) :
    ∀ x : Config (ObstacleAccel A b) ℝ Crossing, 0 ≤ x.state.speed → Vmin ≤ x.state.vObs →
      0 < x.state.posObs → 0 < x.state.pos + n * (A / 2 * ε ^ 2) →
        ∃ z ∈ SetM.run ((intersection A b Vmin ε hA hb).program x), Crossed z.state := by
  induction n with
  | zero =>
    intro x _ _ _ hp
    simp only [Nat.cast_zero, zero_mul, add_zero] at hp
    exact ⟨x, (intersection A b Vmin ε hA hb).mem_program_self x, hp⟩
  | succ n ih =>
    intro x hs hv ho hp
    by_cases hdone : 0 < x.state.pos
    · exact ⟨x, (intersection A b Vmin ε hA hb).mem_program_self x, hdone⟩
    have hε : (0 : ℝ) < ε := ε.2
    have hc : A ∈ SetM.run (crossingController A b Vmin ε x.state) :=
      crossingController_after (Or.inr ho) ⟨by linarith, le_rfl⟩
    refine exists_program_of_step _ (intersection_step_mem ε hA hb x A hc ε hε.le le_rfl hv
      (fun t ht => by nlinarith [ht.1])) (ih _ ?_ hv ?_ ?_)
    · simp only [crossingTraj]
      positivity
    · simp only [crossingTraj]
      have := mul_nonneg (hVmin.le.trans hv) hε.le
      linarith
    · simp only [crossingTraj]
      push_cast at hp
      nlinarith [mul_nonneg hs hε.le]

/-- After either vehicle has passed, the robot can cross. -/
theorem intersection_after_reach (A b Vmin : ℝ) (ε : PosReal) (hA : 0 < A) (hb : 0 < b)
    (hVmin : 0 < Vmin) (x : Config (ObstacleAccel A b) ℝ Crossing) (hs : 0 ≤ x.state.speed)
    (hv : Vmin ≤ x.state.vObs) (h : AfterX x.state.pos x.state.posObs) :
    ∃ z ∈ SetM.run ((intersection A b Vmin ε hA hb).program x), Crossed z.state := by
  by_cases hdone : 0 < x.state.pos
  · exact ⟨x, (intersection A b Vmin ε hA hb).mem_program_self x, hdone⟩
  have ho : 0 < x.state.posObs := h.resolve_left hdone
  have hu : 0 < A / 2 * (ε : ℝ) ^ 2 := by have := ε.2; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (-x.state.pos / (A / 2 * ε ^ 2))
  exact intersection_accelerate A b Vmin ε hA hb hVmin n x hs hv ho
    (by have := (div_lt_iff₀ hu).mp hn; linarith)

/-- Until the obstacle has passed, the robot coasts, brakes or waits; the obstacle passes within
`n` cycles if they cover its distance at the least speed. -/
theorem intersection_wait (A b Vmin : ℝ) (ε : PosReal) (hA : 0 < A) (hb : 0 < b)
    (hVmin : 0 < Vmin) (n : ℕ) :
    ∀ x : Config (ObstacleAccel A b) ℝ Crossing, 0 ≤ x.state.speed → Vmin ≤ x.state.vObs →
      0 < x.state.posObs + n * (Vmin * ε) →
        ∃ z ∈ SetM.run ((intersection A b Vmin ε hA hb).program x), Crossed z.state := by
  have hε : (0 : ℝ) < ε := ε.2
  induction n with
  | zero =>
    intro x hs hv ho
    simp only [Nat.cast_zero, zero_mul, add_zero] at ho
    exact intersection_after_reach A b Vmin ε hA hb hVmin x hs hv (Or.inr ho)
  | succ n ih =>
    intro x hs hv ho
    by_cases hafter : AfterX x.state.pos x.state.posObs
    · exact intersection_after_reach A b Vmin ε hA hb hVmin x hs hv hafter
    push_cast at ho
    have hvε : Vmin * ε ≤ x.state.vObs * ε := mul_le_mul_of_nonneg_right hv hε.le
    rcases crossingController_coast_or_brake (Vmin := Vmin) (ε := ε) (s := x.state) hA.le hb.le
      with hc | ⟨h0, hc⟩
    · -- Coast for a period.
      refine exists_program_of_step _ (intersection_step_mem ε hA hb x 0 hc ε hε.le le_rfl hv
        (fun t _ => by simpa using hs)) (ih _ ?_ hv ?_)
      · simpa [crossingTraj] using hs
      · simp only [crossingTraj]
        linarith
    · have hpos : 0 < x.state.speed := lt_of_le_of_ne hs (Ne.symm h0)
      by_cases hlong : (ε : ℝ) ≤ x.state.speed / b
      · -- Brake for a period.
        refine exists_program_of_step _ (intersection_step_mem ε hA hb x (-b) hc ε hε.le le_rfl
          hv (fun t ht => by
            have h := (le_div_iff₀ hb).mp (ht.2.trans hlong)
            nlinarith)) (ih _ ?_ hv ?_)
        · simp only [crossingTraj]
          have h := (le_div_iff₀ hb).mp hlong
          linarith
        · simp only [crossingTraj]
          linarith
      · -- Brake until stopped, then wait for a period.
        have hT : 0 ≤ x.state.speed / b := div_nonneg hs hb.le
        have hstep := intersection_step_mem ε hA hb x (-b) hc (x.state.speed / b) hT
          (le_of_not_ge hlong) hv (fun t ht => by
            have h := (le_div_iff₀ hb).mp ht.2
            nlinarith)
        refine exists_program_of_step _ hstep ?_
        set y : Config (ObstacleAccel A b) ℝ Crossing :=
          ⟨still hA hb, -b, crossingTraj (-b) x.state (x.state.speed / b),
            x.time + x.state.speed / b⟩
        have hy0 : y.state.speed = 0 := by
          simp only [y, crossingTraj]
          field_simp
          ring
        have hyv : Vmin ≤ y.state.vObs := hv
        have hyo : x.state.posObs ≤ y.state.posObs := by
          simp only [y, crossingTraj]
          have := mul_nonneg (hVmin.le.trans hv) hT
          linarith
        by_cases hafter' : AfterX y.state.pos y.state.posObs
        · exact intersection_after_reach A b Vmin ε hA hb hVmin y (by rw [hy0]) hyv hafter'
        have hc' := crossingController_stopped (Vmin := Vmin) (ε := ε) hA.le hb.le hy0
        refine exists_program_of_step _ (intersection_step_mem ε hA hb y 0 hc' ε hε.le le_rfl hyv
          (fun t _ => by simp [hy0])) (ih _ ?_ hyv ?_)
        · simp [crossingTraj, hy0]
        · simp only [crossingTraj]
          have : Vmin * ε ≤ y.state.vObs * ε := mul_le_mul_of_nonneg_right hyv hε.le
          linarith

/-- Journal Theorem 12 / archive "Cross intersection", liveness: whenever on a run, the robot can
still go on to cross the intersection. -/
theorem intersection_canReach (A b Vmin : ℝ) (ε : PosReal) (hA : 0 < A) (hb : 0 < b)
    (hVmin : 0 < Vmin) :
    (intersection A b Vmin ε hA hb).CanReach
      (pre := fun x => BeforeCrossing Vmin x.state)
      (condition := fun _ => True)
      (goal := fun x => Crossed x.state) where
  reaches x hx y hy _ := by
    have h := (intersection_safety A b Vmin ε hA hb hVmin).ensures x
      (intersection_initial_inv hx) y hy
    have hs : 0 ≤ y.state.speed ∧ Vmin ≤ y.state.vObs := by
      obtain ⟨k, c, ⟨pos, speed, posObs, vObs⟩, t⟩ := y
      exact ⟨h.1, h.2.1⟩
    have hu : 0 < Vmin * (ε : ℝ) := mul_pos hVmin ε.2
    obtain ⟨n, hn⟩ := exists_nat_gt (-y.state.posObs / (Vmin * ε))
    exact intersection_wait A b Vmin ε hA hb hVmin n y hs.1 hs.2
      (by have := (div_lt_iff₀ hu).mp hn; linarith)
  occurs := ⟨⟨still hA hb, 0, ⟨-1, 0, 0, Vmin⟩, 0⟩, ⟨rfl, le_rfl, by norm_num⟩, _,
    (intersection A b Vmin ε hA hb).mem_program_self _, trivial⟩

/-! ## The tests are needed -/

/-- Every decision of Model 1's controller is one of `uncheckedController`. -/
theorem robotController_relaxed {b Ω : ℝ} {drive : SetM ℝ} {margin : ℝ → ℝ → ℝ}
    {sense : Vec2 → ℝ → SetM (Vec2 × ℝ)} {c : Command} {s : Scene} :
    SetM.run (robotController b Ω drive margin sense c s) ⊆
      SetM.run (uncheckedController b Ω drive c s) := by
  intro c' hc
  rcases mem_robotController hc with rfl | ⟨h0, rfl⟩ | ⟨m, -, ha, hω, hr, -⟩
  · obtain ⟨⟩ := s
    simp [uncheckedController]
  · obtain ⟨pos, dir, speed, ω, posObs⟩ := s
    dsimp only at h0
    subst h0
    simp [uncheckedController]
  · obtain ⟨pos, dir, speed, ω, posObs⟩ := s
    simp only [uncheckedController, mem_run_orElse, mem_run_bind, mem_run_pure,
      mem_run_chooseFrom, mem_run_choose]
    exact Or.inr (Or.inr ⟨c'.a, ha, c'.ω, hω, c'.r, hr, c'.posObs, trivial, rfl⟩)

/-- Without its test, the controller of a robot model can take as obstacle point the place where
the robot will be after accelerating from rest for a period. -/
theorem unchecked_counterexample {Vobs Δa : ℝ} (M : SimpleTimeTriggeredModel (robotPlant Vobs Δa))
    (b Ω A : ℝ) (drive : SetM ℝ) (hA : 0 < A) (hΩ : 0 ≤ Ω) (hdrive : A ∈ SetM.run drive)
    (hV : 0 ≤ Vobs) (hΔa : Δa ≤ 1) (s₀ : Scene) (hs₀ : s₀.speed = 0)
    (hEnv : ∀ k s, calm hV hΔa ∈ SetM.run (M.environment k s))
    (hReset : ∀ k c s, M.reset k c s = adopt c s)
    (hRelaxes : ∀ k c s t, SetM.run (M.controller k c s t) ⊆
      SetM.run (uncheckedController b Ω drive c s)) :
    ∃ y ∈ SetM.run (HybridModel.program ({ M.toHybridModel with
        controller := fun _ c s _ => uncheckedController b Ω drive c s
        controller_total := fun k c s t => (M.controller_total k c s t).mono (hRelaxes k c s t) } :
          HybridModel (robotPlant Vobs Δa)) ⟨calm hV hΔa, command₀, s₀, 0⟩),
      0 < y.state.speed ∧ y.state.pos = y.state.posObs := by
  let m : SimpleTimeTriggeredModel (robotPlant Vobs Δa) := { M with
    controller := fun _ c s _ => uncheckedController b Ω drive c s
    controller_total := fun k c s t => (M.controller_total k c s t).mono (hRelaxes k c s t) }
  let k := calm (Δa := Δa) hV hΔa
  let p := (motionTraj (k.δa * A) 1 k.vObs s₀.pos s₀.dir 0 s₀.speed 0 M.period).1
  let c : Command := ⟨A, 0, 1, p⟩
  let x₀ : Config (Disturbance Vobs Δa) Command Scene := ⟨k, command₀, s₀, 0⟩
  have hc : c ∈ SetM.run (m.controller k x₀.command x₀.state x₀.time) := by
    change c ∈ SetM.run (uncheckedController b Ω drive command₀ s₀)
    obtain ⟨pos, dir, speed, ω, posObs⟩ := s₀
    dsimp only at hs₀
    subst hs₀
    simp only [uncheckedController, mem_run_orElse, mem_run_bind, mem_run_pure,
      mem_run_chooseFrom, mem_run_choose]
    exact Or.inr (Or.inr ⟨A, hdrive, 0, ⟨by linarith, hΩ⟩, 1, ⟨one_ne_zero, by ring⟩, p, trivial,
      rfl⟩)
  have hEvol : IsEvolution (sceneTraj (k.δa * c.a) c.r k.vObs (adopt c x₀.state))
      (Evolvable.denotation ((robotPlant Vobs Δa).dynamics k c))
      ((robotPlant Vobs Δa).domain k) (m.reset k c x₀.state) M.period := by
    change IsEvolution _ _ _ (M.reset k c x₀.state) _
    rw [hReset]
    exact sceneTraj_evolution k c (adopt c x₀.state) M.period (fun t ht => by
      change 0 ≤ s₀.speed + 1 * A * t
      rw [hs₀]
      nlinarith [ht.1])
  have hStep := m.mem_step_of_evolution x₀ (hEnv _ _) hc M.period.2.le le_rfl hEvol
  refine ⟨_, m.mem_program_step (m.mem_program_self x₀) hStep, ?_, ?_⟩
  · change 0 < s₀.speed + 1 * A * M.period
    rw [hs₀]
    have := M.period.2
    positivity
  · change p = p + (M.period : ℝ) • (0 : Vec2)
    rw [smul_zero, add_zero]

/-- A robot at the obstacle point is not apart from it. -/
theorem not_separated {s : Scene} (hp : s.pos = s.posObs) : ¬ Separated s := by
  obtain ⟨pos, dir, speed, ω, posObs⟩ := s
  dsimp only at hp
  subst hp
  simp [Separated]

/-- A moving robot at the obstacle point violates passive safety. -/
theorem not_passiveSafe {s : Scene} (hs : 0 < s.speed) (hp : s.pos = s.posObs) :
    ¬ PassiveSafe s := by
  obtain ⟨pos, dir, speed, ω, posObs⟩ := s
  dsimp only at hs hp
  subst hp
  intro h
  simpa using h hs

/-- A moving robot at the obstacle point violates passive-friendly safety. -/
theorem not_passiveFriendlySafe {bObs τ Vobs ε : ℝ} {v : Vec2} {s : Scene}
    (hC : 0 ≤ friendlyMargin bObs τ Vobs) (hs : 0 < s.speed) (hp : s.pos = s.posObs) :
    ¬ PassiveFriendlySafe bObs τ Vobs ε v s := by
  obtain ⟨pos, dir, speed, ω, posObs⟩ := s
  dsimp only at hs hp
  subst hp
  intro h
  have := h.1 hs
  simp at this
  linarith

/-- Every decision of Model 6's controller is one of `orientationUnchecked`. -/
theorem orientationController_relaxed {A b Vobs Ω γ : ℝ} {ε : PosReal} {c : OrientationCommand}
    {s : OrientationScene} :
    SetM.run (orientationController A b Vobs Ω γ ε c s) ⊆
      SetM.run (orientationUnchecked A b Ω c s) := by
  intro c' hc
  rcases mem_orientationController hc with rfl | ⟨h0, rfl⟩ | ⟨ha, hβ, hω, hr, -, -⟩
  · obtain ⟨⟩ := s
    simp [orientationUnchecked]
  · obtain ⟨pos, dir, speed, ω, posObs, β⟩ := s
    dsimp only at h0
    subst h0
    simp [orientationUnchecked]
  · obtain ⟨pos, dir, speed, ω, posObs, β⟩ := s
    obtain ⟨⟨a, ω', r, o⟩, β', vis⟩ := c'
    dsimp only at ha hβ hω hr
    subst ha hβ
    simp only [orientationUnchecked, mem_run_orElse, mem_run_bind, mem_run_pure,
      mem_run_chooseFrom, mem_run_choose]
    exact Or.inr (Or.inr ⟨vis, trivial, ω', hω, r, hr, o, trivial, rfl⟩)

/-- Every decision of Model 12's controller is one of `nobsUnchecked`. -/
theorem nobsController_relaxed {A b Ω : ℝ} {ε : PosReal} {obsIds : Set Obstacle}
    {Vobs : Obstacle → ℝ} {c : NobsCommand} {s : Robot × (Obstacle → Vec2)} :
    SetM.run (nobsController A b Ω ε obsIds Vobs c s) ⊆ SetM.run (nobsUnchecked A b Ω c s) := by
  intro c' hc
  obtain ⟨robot, posObs⟩ := s
  rcases mem_nobsController hc with rfl | ⟨h0, rfl⟩ | ⟨ha, hω, hr, -⟩
  · obtain ⟨⟩ := robot
    simp [nobsUnchecked]
  · obtain ⟨pos, dir, speed, ω⟩ := robot
    dsimp only at h0
    subst h0
    simp [nobsUnchecked]
  · obtain ⟨pos, dir, speed, ω⟩ := robot
    simp only [nobsUnchecked, mem_run_orElse, mem_run_bind, mem_run_pure, mem_run_chooseFrom]
    exact Or.inr (Or.inr ⟨c'.a, ha, c'.ω, hω, c'.r, hr, rfl⟩)

/-- Every decision of Model 14's controller is an acceleration in `[-b, A]`. -/
theorem crossingController_relaxed {A b Vmin : ℝ} {ε : PosReal} {s : Crossing} (hA : 0 ≤ A)
    (hb : 0 ≤ b) :
    SetM.run (crossingController A b Vmin ε s) ⊆ SetM.run (anyAcceleration A b) := by
  intro a h
  obtain ⟨pos, speed, posObs, vObs⟩ := s
  simp only [crossingController, mem_run_orElse, mem_run_bind, mem_run_pure, mem_run_ite,
    mem_run_abort, mem_run_chooseFrom] at h
  rcases h with ⟨-, ha⟩ | ⟨-, ⟨-, ha⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl | (⟨-, rfl⟩ | ⟨-, -, hF, -⟩) |
    (⟨-, rfl⟩ | ⟨-, -, hF, -⟩)⟩⟩⟩
  · exact ha
  · exact ⟨by linarith [ha.1], ha.2⟩
  · exact ⟨by linarith, hA⟩
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨by linarith, hA⟩
  · exact hF.elim
  · exact ⟨by linarith, le_rfl⟩
  · exact hF.elim

/-- Model 13 with any acceleration in `[-b, A]`. -/
def waypointRelaxed (A b g Δg Vg : ℝ) (ε : PosReal) (hAb : -b ≤ A) :
    SimpleTimeTriggeredModel linePlant :=
  { waypoint A b g Δg Vg ε with
    controller := fun _ _ _ _ => anyAcceleration A b
    controller_total := fun _ _ _ _ => ⟨A, hAb, le_rfl⟩ }

/-- Accelerating fully, `waypointRelaxed` passes any point within `n` cycles if they cover the
distance. -/
theorem waypointRelaxed_run (A b g Δg Vg : ℝ) (ε : PosReal) (hA : 0 < A) (hAb : -b ≤ A)
    (n : ℕ) : ∀ x : Config Unit ℝ Line, 0 ≤ x.state.speed →
      g + Δg ≤ x.state.pos + n * (A / 2 * ε ^ 2) →
        ∃ y ∈ SetM.run ((waypointRelaxed A b g Δg Vg ε hAb).program x), g + Δg ≤ y.state.pos := by
  induction n with
  | zero =>
    intro x _ hp
    simp only [Nat.cast_zero, zero_mul, add_zero] at hp
    exact ⟨x, (waypointRelaxed A b g Δg Vg ε hAb).mem_program_self x, hp⟩
  | succ n ih =>
    intro x hs hp
    have hε : (0 : ℝ) < ε := ε.2
    have hc : A ∈ SetM.run ((waypointRelaxed A b g Δg Vg ε hAb).controller x.context x.command
        x.state x.time) := ⟨hAb, le_rfl⟩
    have hstep := (waypointRelaxed A b g Δg Vg ε hAb).mem_step_of_evolution x
      ((waypointRelaxed A b g Δg Vg ε hAb).environment_stays _ _) hc hε.le le_rfl
      (lineTraj_evolution A x.state ε (fun t ht => by nlinarith [ht.1]))
    refine exists_program_of_step _ hstep
      (ih ⟨x.context, A, lineTraj A x.state ε, x.time + ε⟩ ?_ ?_)
    · simp only [lineTraj]
      positivity
    · simp only [lineTraj]
      push_cast at hp
      nlinarith [mul_nonneg hs hε.le]

/-- Without its clearance test, Model 2 can drive into the obstacle point. -/
theorem staticSafety_testNeeded (A b Ω : ℝ) (ε : PosReal) (hBounds : Bounds A b 0 ε)
    (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (staticSafety A b Ω ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => Separated x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s)  := by
  have hRelaxes : ∀ k c s t, SetM.run ((staticSafety A b Ω ε).controller k c s t) ⊆
      SetM.run (uncheckedController b Ω (pure A) c s) := fun _ c s _ =>
    robotController_relaxed (margin := fun speed _ => stoppingMargin A b 0 ε speed)
      (sense := exact) (c := c) (s := s)
  obtain ⟨y, hy, -, hp⟩ := unchecked_counterexample (staticSafety A b Ω ε) b Ω A (pure A) hA hΩ
    rfl le_rfl le_rfl ⟨e₀, e₀, 0, 0, 0⟩ rfl (fun _ _ => mem_choose) (fun _ _ _ => rfl) hRelaxes
  exact ⟨hRelaxes, _, initial_example, y, hy, not_separated hp⟩

/-- Without its clearance test, Model 3 can drive into the obstacle point. -/
theorem passiveSafety_testNeeded (A b Vobs Ω : ℝ) (ε : PosReal) (hBounds : Bounds A b Vobs ε)
    (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (passiveSafety A b Vobs Ω ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s)  := by
  have hRelaxes : ∀ k c s t, SetM.run ((passiveSafety A b Vobs Ω ε).controller k c s t) ⊆
      SetM.run (uncheckedController b Ω (pure A) c s) := fun _ c s _ =>
    robotController_relaxed (margin := fun speed _ => stoppingMargin A b Vobs ε speed)
      (sense := exact) (c := c) (s := s)
  obtain ⟨y, hy, hs, hp⟩ := unchecked_counterexample (passiveSafety A b Vobs Ω ε) b Ω A (pure A)
    hA hΩ rfl hBounds.2.2.1 le_rfl ⟨e₀, e₀, 0, 0, 0⟩ rfl (fun _ _ => mem_choose)
    (fun _ _ _ => rfl) hRelaxes
  exact ⟨hRelaxes, _, initial_example, y, hy, not_passiveSafe hs hp⟩

/-- Without its clearance test, Model 4 can drive into the obstacle point. -/
theorem passiveFriendlySafety_testNeeded (A b bObs τ Vobs Ω : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hτ : 0 ≤ τ) (hbObs : 0 < bObs) (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (passiveFriendlySafety A b bObs τ Vobs Ω ε).ControllerNeeded
      (pre := fun x => FriendlyInitial bObs τ Vobs x.state)
      (post := fun x => PassiveFriendlySafe bObs τ Vobs ε x.context.vObs x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s)  := by
  have hRelaxes : ∀ k c s t,
      SetM.run ((passiveFriendlySafety A b bObs τ Vobs Ω ε).controller k c s t) ⊆
        SetM.run (uncheckedController b Ω (pure A) c s) := fun _ c s _ =>
    robotController_relaxed
      (margin := fun speed _ => stoppingMargin A b Vobs ε speed + friendlyMargin bObs τ Vobs)
      (sense := exact) (c := c) (s := s)
  have hC := friendlyMargin_nonneg hbObs hτ hBounds.2.2.1
  obtain ⟨y, hy, hs, hp⟩ := unchecked_counterexample (passiveFriendlySafety A b bObs τ Vobs Ω ε)
    b Ω A (pure A) hA hΩ rfl hBounds.2.2.1 le_rfl
    ⟨0, e₀, 0, 0, (friendlyMargin bObs τ Vobs + 1) • e₀⟩ rfl (fun _ _ => mem_choose)
    (fun _ _ _ => rfl) hRelaxes
  refine ⟨hRelaxes, ⟨calm hBounds.2.2.1 le_rfl, command₀,
    ⟨0, e₀, 0, 0, (friendlyMargin bObs τ Vobs + 1) • e₀⟩, 0⟩, ⟨rfl, ?_, norm_e₀⟩, y, hy,
    not_passiveFriendlySafe hC hs hp⟩
  simp only [infNorm, e₀, zero_sub, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_eq_same,
      smul_eq_mul, mul_one, neg_add_rev, ne_eq, one_ne_zero, not_false_eq_true,
      PiLp.single_eq_of_ne, mul_zero, neg_zero, abs_zero, abs_nonneg, sup_of_le_left]
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- Without its tests, Model 6 can drive into a visible obstacle point. -/
theorem passiveOrientationSafety_testNeeded (A b Vobs Ω γ : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hγ : 0 < γ) (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (passiveOrientationSafety A b Vobs Ω γ ε).ControllerNeeded
      (pre := fun x => OrientationInitial x.state ∧ x.command.r ≠ 0)
      (post := fun x => OrientationSafe γ x.command.visible x.state)
      (relaxed := fun _ c s _ => orientationUnchecked A b Ω c s)  := by
  have hRelaxes : ∀ k c s t,
      SetM.run ((passiveOrientationSafety A b Vobs Ω γ ε).controller k c s t) ⊆
        SetM.run (orientationUnchecked A b Ω c s) := fun _ c s _ =>
    orientationController_relaxed (Vobs := Vobs) (γ := γ) (ε := ε) (c := c) (s := s)
  let M := passiveOrientationSafety A b Vobs Ω γ ε
  let m : SimpleTimeTriggeredModel (orientationPlant Vobs) := { M with
    controller := fun _ c s _ => orientationUnchecked A b Ω c s
    controller_total := fun k c s t => (M.controller_total k c s t).mono (hRelaxes k c s t) }
  let k := calm (Δa := 1) hBounds.2.2.1 le_rfl
  let p := (motionTraj (k.δa * A) 1 k.vObs e₀ e₀ 0 0 0 ε).1
  let c : OrientationCommand := { a := A, ω := 0, r := 1, posObs := p, β := 0, visible := true }
  let x₀ : Config (Disturbance Vobs 1) OrientationCommand OrientationScene :=
    ⟨k, orientationCommand₀, ⟨e₀, e₀, 0, 0, 0, 0⟩, 0⟩
  have hc : c ∈ SetM.run (m.controller k x₀.command x₀.state x₀.time) := by
    change c ∈ SetM.run (orientationUnchecked A b Ω orientationCommand₀ ⟨e₀, e₀, 0, 0, 0, 0⟩)
    simp only [orientationUnchecked, mem_run_orElse, mem_run_bind, mem_run_pure,
      mem_run_chooseFrom, mem_run_choose]
    exact Or.inr (Or.inr ⟨true, trivial, 0, ⟨by linarith, hΩ⟩, 1, ⟨one_ne_zero, by ring⟩, p,
      trivial, rfl⟩)
  have hEvol := orientationTraj_evolution k c (m.reset k c x₀.state) ε (fun t ht => by
    change 0 ≤ 0 + 1 * A * t
    nlinarith [ht.1])
  have hStep := m.mem_step_of_evolution x₀ mem_choose hc ε.2.le le_rfl hEvol
  refine ⟨hRelaxes, x₀, ⟨⟨rfl, by simp [norm_e₀], norm_e₀, rfl⟩, one_ne_zero⟩, _,
    m.mem_program_step (m.mem_program_self x₀) hStep, fun h => ?_⟩
  have h1 := h (by
    change 0 < 0 + 1 * A * ε
    have := ε.2
    positivity)
  change 0 < ‖p - (p + (ε : ℝ) • (0 : Vec2))‖ ∨ (true = false ∧ _) at h1
  rcases h1 with h1 | ⟨h1, -⟩
  · rw [smul_zero, add_zero, sub_self, norm_zero] at h1
    exact lt_irrefl 0 h1
  · exact Bool.noConfusion h1

/-- Without its clearance test, Model 7 can drive into the obstacle point. -/
theorem actualAcceleration_testNeeded (A b Vobs Ω : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (actualAcceleration A b Vobs Ω ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state)
      (relaxed := fun _ c s _ =>
        uncheckedController b Ω (chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ A}) c s)  := by
  have hRelaxes : ∀ k c s t, SetM.run ((actualAcceleration A b Vobs Ω ε).controller k c s t) ⊆
      SetM.run (uncheckedController b Ω (chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ A}) c s) :=
    fun _ c s _ => robotController_relaxed (margin := fun speed a => actualMargin b Vobs ε speed a)
      (sense := exact) (c := c) (s := s)
  obtain ⟨y, hy, hs, hp⟩ := unchecked_counterexample (actualAcceleration A b Vobs Ω ε) b Ω A
    (chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ A}) hA hΩ ⟨by linarith [hBounds.2.1], le_rfl⟩
    hBounds.2.2.1 le_rfl ⟨e₀, e₀, 0, 0, 0⟩ rfl (fun _ _ => mem_choose) (fun _ _ _ => rfl)
    hRelaxes
  exact ⟨hRelaxes, _, initial_example, y, hy, not_passiveSafe hs hp⟩

/-- Without its clearance test, Model 8 can drive into the obstacle point. -/
theorem locationUncertainty_testNeeded (A b Vobs Ω Δp : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hΔp : 0 ≤ Δp) (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (locationUncertainty A b Vobs Ω Δp ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s)  := by
  have hRelaxes : ∀ k c s t,
      SetM.run ((locationUncertainty A b Vobs Ω Δp ε).controller k c s t) ⊆
        SetM.run (uncheckedController b Ω (pure A) c s) := fun _ c s _ =>
    robotController_relaxed (margin := fun speed _ => stoppingMargin A b Vobs ε speed + Δp)
      (sense := locate Δp) (c := c) (s := s)
  obtain ⟨y, hy, hs, hp⟩ := unchecked_counterexample (locationUncertainty A b Vobs Ω Δp ε) b Ω A
    (pure A) hA hΩ rfl hBounds.2.2.1 le_rfl ⟨e₀, e₀, 0, 0, 0⟩ rfl (fun _ _ => mem_choose)
    (fun _ _ _ => rfl) hRelaxes
  exact ⟨hRelaxes, _, initial_example, y, hy, not_passiveSafe hs hp⟩

/-- Without its clearance test, Model 9 can drive into the obstacle point. -/
theorem actuatorUncertainty_testNeeded (A b Vobs Ω Δa : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hΔa : 0 < Δa) (hΔa1 : Δa ≤ 1) (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (actuatorUncertainty A b Vobs Ω Δa ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s)  := by
  have hRelaxes : ∀ k c s t,
      SetM.run ((actuatorUncertainty A b Vobs Ω Δa ε).controller k c s t) ⊆
        SetM.run (uncheckedController b Ω (pure A) c s) := fun _ c s _ =>
    robotController_relaxed (margin := fun speed _ => stoppingMargin A (b * Δa) Vobs ε speed)
      (sense := exact) (c := c) (s := s)
  obtain ⟨y, hy, hs, hp⟩ := unchecked_counterexample (actuatorUncertainty A b Vobs Ω Δa ε) b Ω A
    (pure A) hA hΩ rfl hBounds.2.2.1 hΔa1 ⟨e₀, e₀, 0, 0, 0⟩ rfl (fun _ _ => mem_choose)
    (fun _ _ _ => rfl) hRelaxes
  exact ⟨hRelaxes, _, initial_example, y, hy, not_passiveSafe hs hp⟩

/-- Without its clearance test, Model 10 can drive into the obstacle point. -/
theorem velocityUncertainty_testNeeded (A b Vobs Ω Δs : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hΔs : 0 ≤ Δs) (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (velocityUncertainty A b Vobs Ω Δs ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s)  := by
  have hRelaxes : ∀ k c s t,
      SetM.run ((velocityUncertainty A b Vobs Ω Δs ε).controller k c s t) ⊆
        SetM.run (uncheckedController b Ω (pure A) c s) := fun _ c s _ =>
    robotController_relaxed (margin := fun speed _ => stoppingMargin A b Vobs ε speed)
      (sense := sense Δs) (c := c) (s := s)
  obtain ⟨y, hy, hs, hp⟩ := unchecked_counterexample (velocityUncertainty A b Vobs Ω Δs ε) b Ω A
    (pure A) hA hΩ rfl hBounds.2.2.1 le_rfl ⟨e₀, e₀, 0, 0, 0⟩ rfl (fun _ _ => mem_choose)
    (fun _ _ _ => rfl) hRelaxes
  exact ⟨hRelaxes, _, initial_example, y, hy, not_passiveSafe hs hp⟩

/-- Without its clearance test, Model 11 can drive into the obstacle point. -/
theorem asynchronous_testNeeded (A b Vobs Ω : ℝ) (ε : PosReal) (hBounds : Bounds A b Vobs ε)
    (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (asynchronous A b Vobs Ω ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s)  := by
  have hRelaxes : ∀ k c s t, SetM.run ((asynchronous A b Vobs Ω ε).controller k c s t) ⊆
      SetM.run (uncheckedController b Ω (pure A) c s) := fun _ c s _ => by
    change SetM.run (robotController b Ω (pure A)
      (fun speed _ => stoppingMargin A b Vobs ε speed) exact c s) ⊆ _
    exact robotController_relaxed
  obtain ⟨y, hy, hs, hp⟩ := unchecked_counterexample (asynchronous A b Vobs Ω ε) b Ω A (pure A)
    hA hΩ rfl hBounds.2.2.1 le_rfl ⟨e₀, e₀, 0, 0, 0⟩ rfl (fun _ _ => mem_choose)
    (fun _ _ _ => rfl) hRelaxes
  exact ⟨hRelaxes, _, initial_example, y, hy, not_passiveSafe hs hp⟩

/-- Without its clearance test, Model 12 can drive into a tracked obstacle. -/
theorem multipleObstacles_testNeeded (A b Ω : ℝ) (ε : PosReal) (obsIds : Set Obstacle)
    (Vobs : Obstacle → ℝ) (hBounds : 0 ≤ A ∧ 0 < b ∧ 0 ≤ Ω) (hVobs : ∀ i ∈ obsIds, 0 ≤ Vobs i)
    (hTracked : obsIds.Nonempty) (hA : 0 < A) :
    (multipleObstacles A b Ω ε obsIds Vobs).ControllerNeeded
      (pre := fun x =>
        NobsInitial x.state ∧ x.command.r ≠ 0 ∧ VelocitiesBounded obsIds Vobs x.context)
      (post := fun x => NobsSafe obsIds x.state)
      (relaxed := fun _ c s _ => nobsUnchecked A b Ω c s)  := by
  have hRelaxes : ∀ k c s t,
      SetM.run ((multipleObstacles A b Ω ε obsIds Vobs).controller k c s t) ⊆
        SetM.run (nobsUnchecked A b Ω c s) := fun _ c s _ =>
    nobsController_relaxed (ε := ε) (obsIds := obsIds) (Vobs := Vobs) (c := c) (s := s)
  let M := multipleObstacles A b Ω ε obsIds Vobs
  let m : SimpleTimeTriggeredModel (nobsPlant obsIds) := { M with
    controller := fun _ c s _ => nobsUnchecked A b Ω c s
    controller_total := fun k c s t => (M.controller_total k c s t).mono (hRelaxes k c s t) }
  let p := (motionTraj A 1 0 0 e₀ 0 0 0 ε).1
  let c : NobsCommand := ⟨A, 0, 1⟩
  let x₀ : Config (Obstacle → Vec2) NobsCommand (Robot × (Obstacle → Vec2)) :=
    ⟨fun _ => 0, ⟨0, 0, 1⟩, (⟨0, e₀, 0, 0⟩, fun _ => p), 0⟩
  have hc : c ∈ SetM.run (m.controller x₀.context x₀.command x₀.state x₀.time) := by
    change c ∈ SetM.run (nobsUnchecked A b Ω ⟨0, 0, 1⟩ (⟨0, e₀, 0, 0⟩, fun _ => p))
    simp only [nobsUnchecked, mem_run_orElse, mem_run_bind, mem_run_pure, mem_run_chooseFrom]
    exact Or.inr (Or.inr ⟨A, ⟨by linarith [hBounds.2.1], le_rfl⟩, 0,
      ⟨by linarith [hBounds.2.2], hBounds.2.2⟩, 1, ⟨one_ne_zero, by ring⟩, rfl⟩)
  have hEvol := nobsTraj_evolution (obsIds := obsIds) (fun _ => 0) c ⟨0, e₀, 0, 0⟩ (fun _ => p) ε
    (fun t ht => by
      change 0 ≤ 0 + A * t
      nlinarith [ht.1])
  have hStep := m.mem_step_of_evolution x₀ (ctrl_obstacles_self obsIds Vobs _) hc ε.2.le le_rfl
    hEvol
  obtain ⟨i, hi⟩ := hTracked
  refine ⟨hRelaxes, x₀, ⟨⟨rfl, norm_e₀⟩, one_ne_zero, fun j hj => by
    change ‖(0 : Vec2)‖ ≤ Vobs j
    simpa using hVobs j hj⟩, _,
    m.mem_program_step (m.mem_program_self x₀) hStep, fun h => ?_⟩
  have h1 := h (by
    change 0 + A * ε ≠ 0
    have := ε.2
    positivity) i hi
  change 0 < infNorm (p - (p + (ε : ℝ) • (0 : Vec2))) at h1
  rw [smul_zero, add_zero, sub_self] at h1
  simp [infNorm] at h1

/-- Without its tests, Model 13 can drive past the waypoint region. -/
theorem waypoint_testNeeded (A b g Δg Vg : ℝ) (ε : PosReal) (hBounds : WaypointBounds A b ε Δg Vg) :
    (waypoint A b g Δg Vg ε).ControllerNeeded
      (pre := fun x => BeforeWaypoint g Δg x.state)
      (post := fun x => BeforeFarBoundary g Δg x.state)
      (relaxed := fun _ _ _ _ => anyAcceleration A b)  := by
  obtain ⟨hA, hb, hε, hVg, hΔg⟩ := hBounds
  have hAb : -b ≤ A := by linarith
  have hRelaxes : ∀ k c s t, SetM.run ((waypoint A b g Δg Vg ε).controller k c s t) ⊆
      SetM.run (anyAcceleration A b) := fun _ _ _ _ a ha => by
    rcases mem_waypointController ha with rfl | ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, h1, -, h2⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, hA.le⟩
    · exact ⟨hAb, le_rfl⟩
    · exact ⟨h1, h2⟩
  have hu : 0 < A / 2 * (ε : ℝ) ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * Δg + 1) / (A / 2 * ε ^ 2))
  obtain ⟨y, hy, hpos⟩ := waypointRelaxed_run A b g Δg Vg ε hA hAb n ⟨(), 0, ⟨g - Δg - 1, 0⟩, 0⟩
    le_rfl (by
      have := (div_lt_iff₀ hu).mp hn
      change g + Δg ≤ g - Δg - 1 + n * (A / 2 * ε ^ 2)
      linarith)
  refine ⟨hRelaxes, ⟨(), 0, ⟨g - Δg - 1, 0⟩, 0⟩, ⟨rfl, by linarith⟩, y, hy, ?_⟩
  obtain ⟨k, c, ⟨pos, speed⟩, t⟩ := y
  exact fun h => absurd h (not_lt.mpr hpos)

/-- Without its tests, Model 14 can drive into the obstacle at the intersection. -/
theorem intersection_testNeeded (A b Vmin : ℝ) (ε : PosReal) (hA : 0 < A) (hb : 0 < b)
    (hVmin : 0 < Vmin) :
    (intersection A b Vmin ε hA hb).ControllerNeeded
      (pre := fun x => BeforeCrossing Vmin x.state)
      (post := fun x => NoCollision x.state)
      (relaxed := fun _ _ _ _ => anyAcceleration A b)  := by
  have hRelaxes : ∀ k c s t, SetM.run ((intersection A b Vmin ε hA hb).controller k c s t) ⊆
      SetM.run (anyAcceleration A b) := fun _ _ s _ =>
    crossingController_relaxed (Vmin := Vmin) (ε := ε) (s := s) hA.le hb.le
  let M := intersection A b Vmin ε hA hb
  let m : SimpleTimeTriggeredModel (crossingPlant A b Vmin) := { M with
    controller := fun _ _ _ _ => anyAcceleration A b
    controller_total := fun k c s t => (M.controller_total k c s t).mono (hRelaxes k c s t) }
  let x₀ : Config (ObstacleAccel A b) ℝ Crossing :=
    ⟨still hA hb, 0, ⟨-(A / 2 * ε ^ 2), 0, -(Vmin * ε), Vmin⟩, 0⟩
  have hc : A ∈ SetM.run (m.controller x₀.context x₀.command x₀.state x₀.time) :=
    ⟨by linarith, le_rfl⟩
  have hStep := m.mem_step_of_evolution x₀ mem_choose hc ε.2.le le_rfl
    (crossingTraj_evolution hA hb A x₀.state ε le_rfl (fun t ht => by
      change 0 ≤ 0 + A * t
      nlinarith [ht.1]))
  have hε : (0 : ℝ) < ε := ε.2
  refine ⟨hRelaxes, x₀, ⟨rfl, le_rfl, by
      have := mul_pos hA (pow_pos hε 2)
      linarith⟩, _,
    m.mem_program_step (m.mem_program_self x₀) hStep, fun h => h ?_ ?_⟩
  · change -(A / 2 * ε ^ 2) + 0 * ε + A / 2 * ε ^ 2 = 0
    ring
  · change -(Vmin * ε) + Vmin * ε = 0
    ring

end IJRR17.Structured
