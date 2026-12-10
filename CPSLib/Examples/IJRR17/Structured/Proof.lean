import CPSLib.Examples.IJRR17.Structured.Model
import CPSLib.Examples.IJRR17.Lemmas
import CPSLib.Stdlib.ModelFacts
import CPSLib.Tactic.OdeDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ground-Robot Obstacle Avoidance and Navigation (IJRR17): proofs of the claims of the hybrid models

This file imports the hybrid models and the shared lemmas (`CPSLib.Examples.IJRR17.Lemmas`), not
`Challenge.lean`. The flow of every model is a flow of an ODE of `Defs` with its fields reordered
(`scene_flow`, `orientation_flow`, `nobs_flow`, `line_flow`, `crossing_flow`, all by
`mem_evolve_map`). So the archive's invariants of the flows, proved once in `Lemmas`, apply to
the hybrid models as they do to the programs of `Direct/`.

- Safety (`SimpleTimeTriggeredModel.Safety`): the invariant is the archive's loop invariant, read
  on the state and the last command. The controller's test establishes it at a decision, and the
  flow keeps it:
  - Models 2--4 and 7--10: the stopping-distance invariant (`PassiveSceneInv`, with the friendly
    margin in Model 4: `FriendlySceneInv`), for every instance of the dynamic-window loop
    (`dynamicWindow_passive_safety`);
  - Model 11: the remaining-reaction-time invariant, carried over each segment between interrupts
    (`reaction_segment`, `interruptedFlow_induction`);
  - Model 6: the orientation invariant together with the relation `ω·r = s` of the chosen curve
    (`OrientationSceneInv`);
  - Model 12: the passive invariant for every tracked obstacle (`NobsSceneInv`), while the
    environment keeps every tracked velocity within its bound (`ctrl_obstacles_bounded`);
  - Models 13 and 14: the waypoint and intersection invariants (`WaypointSceneInv`,
    `CrossingSceneInv`).
- Continuation (`timeLockFree_of_uniform`): every decision can start its flow, and from every
  reachable configuration a run gains a whole period by braking, or by staying once stopped. The
  robot then follows an explicit trajectory (`sceneTraj`, `orientationTraj`, `nobsTraj`,
  `lineTraj`, `crossingTraj`): `robot_gain`, `orientation_gain`, `nobs_gain`, `waypoint_gain`,
  `intersection_gain`.

The sanity claims (`CanReach`, `ControllerNeeded`) are proved in `Sanity/Proof.lean`.
-/

noncomputable section

open CPSLib
open Std.WP

namespace IJRR17.Structured

/-! ## Specifications -/

/-- The robot is stopped, apart from the obstacle point, with a unit heading: the initial state of
archive Theorems 1, 2 and 5--9. -/
def Initial : Scene → Prop
  | { pos, dir, speed, posObs, .. } => speed = 0 ∧ 0 < ‖pos - posObs‖ ∧ UnitDirection dir

/-- The robot is apart from the obstacle point: static safety, archive Theorem 1. -/
def Separated : Scene → Prop
  | { pos, posObs, .. } => 0 < ‖pos - posObs‖

/-- Passive safety, journal (26): no collision while the robot drives. -/
def PassiveSafe : Scene → Prop
  | { pos, speed, posObs, .. } => 0 < speed → 0 < ‖pos - posObs‖

/-- The initial state of archive Theorem 3: the robot is stopped with a unit heading, and the
obstacle point is beyond the obstacle's stopping distance `η_obs`. -/
def FriendlyInitial (bObs τ Vobs : ℝ) : Scene → Prop
  | { pos, dir, speed, posObs, .. } =>
    speed = 0 ∧ friendlyMargin bObs τ Vobs < infNorm (pos - posObs) ∧ UnitDirection dir

/-- The refined obstacle of Model 5 has stopped, apart from the robot at `pos`. -/
def StoppedApart (pos : Vec2) : Vec2 × ℝ → Prop
  | (posObs, speedObs) => 0 < ‖pos - posObs‖ ∧ speedObs = 0

/-- Passive-friendly safety, journal `ψ_pfs`, for the obstacle velocity `vObs`. While driving,
the robot keeps the obstacle's stopping distance `η_obs`. From such a clearance, the refined
obstacle of Model 5, moving with the speed and direction of its current velocity, can come to a
stop without a collision (journal (35)); the robot does not move in that program. -/
def PassiveFriendlySafe (bObs τ Vobs ε : ℝ) (vObs : Vec2) : Scene → Prop
  | { pos, speed, posObs, .. } =>
    (0 < speed → friendlyMargin bObs τ Vobs < ‖pos - posObs‖) ∧
    (∀ (speedObs : ℝ) (dirObs : Vec2),
      speedObs = ‖vObs‖ → speedObs • dirObs = vObs →
        friendlyMargin bObs τ Vobs < ‖pos - posObs‖ →
        ∃ res ∈ SetM.run (obstacleProg bObs Vobs ε dirObs posObs speedObs), StoppedApart pos res)

/-- The initial state of archive Theorem 4: as `Initial`, at the start of a curve. -/
def OrientationInitial : OrientationScene → Prop
  | { pos, dir, speed, posObs, β, .. } =>
    speed = 0 ∧ 0 < ‖pos - posObs‖ ∧ UnitDirection dir ∧ β = 0

/-- Passive orientation safety, journal (36): while the robot drives, it is apart from the
obstacle point, or the point was invisible when the curve was chosen and the robot has not yet
turned out of the region it could see. -/
def OrientationSafe (γ : ℝ) (visible : Bool) : OrientationScene → Prop
  | { pos, speed, posObs, β, .. } =>
    0 < speed → 0 < ‖pos - posObs‖ ∨ (visible = false ∧ |β| < γ)

/-- The initial state of Theorem 10: the robot is stopped with a unit heading. -/
def NobsInitial : Robot × (Obstacle → Vec2) → Prop
  | ({ dir, speed, .. }, _) => speed = 0 ∧ UnitDirection dir

/-- Every tracked obstacle moves with speed at most its bound. -/
def VelocitiesBounded (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ) (vObs : Obstacle → Vec2) :
    Prop :=
  ∀ i ∈ obsIds, ‖vObs i‖ ≤ Vobs i

/-- Passive safety for every tracked obstacle, journal Theorem 10. -/
def NobsSafe (obsIds : Set Obstacle) : Robot × (Obstacle → Vec2) → Prop
  | ({ pos, speed, .. }, posObs) => speed ≠ 0 → ∀ i ∈ obsIds, 0 < infNorm (pos - posObs i)

/-- The robot is stopped before the waypoint region. -/
def BeforeWaypoint (g Δg : ℝ) : Line → Prop
  | { pos, speed } => speed = 0 ∧ pos < g - Δg

/-- The robot is before the far boundary of the waypoint region. -/
def BeforeFarBoundary (g Δg : ℝ) : Line → Prop
  | { pos, .. } => pos < g + Δg

/-- The robot is stopped before the intersection, and the obstacle drives at least at `Vmin`. -/
def BeforeCrossing (Vmin : ℝ) : Crossing → Prop
  | { pos, speed, vObs, .. } => speed = 0 ∧ Vmin ≤ vObs ∧ pos < 0

/-- The robot and the obstacle are never at the intersection together. -/
def NoCollision : Crossing → Prop
  | { pos, posObs, .. } => pos = 0 → posObs ≠ 0

/-! ## Flows of the models as flows of `Defs` -/

/-- A flow carried along a map that takes the trajectories of one ODE to trajectories of another
and one domain into the other. -/
theorem mem_evolve_map {α β σ τ : Type} [Evolvable α σ] [Evolvable β τ]
    {ode : α} {ode' : β} {dom : σ → Prop} {dom' : τ → Prop} (f : σ → τ)
    (hode : ∀ traj I, Evolvable.denotation ode traj I →
      Evolvable.denotation ode' (fun t => f (traj t)) I)
    (hdom : ∀ s, dom s → dom' (f s)) {s s' : σ}
    (h : s' ∈ SetM.run (evolve ode dom s)) : f s' ∈ SetM.run (evolve ode' dom' (f s)) := by
  obtain ⟨T, hT, traj, hEvol, rfl⟩ := (mem_evolve_iff _ _ _ _).mp h
  exact (mem_evolve_iff _ _ _ _).mpr ⟨T, hT, fun t => f (traj t),
    ⟨congrArg f hEvol.1, fun t ht => hdom _ (hEvol.2.1 t ht), hode _ _ hEvol.2.2⟩, rfl⟩

/-- The fields of a scene, in the order of `motionODE`. -/
def sceneFields : Scene × ℝ → (Vec2 × Vec2 × ℝ × ℝ × Vec2) × ℝ
  | ({ pos, dir, speed, ω, posObs }, t) => ((pos, dir, speed, ω, posObs), t)

/-- A flow of the robot plant is a flow of `motionODE` in `domain`. -/
theorem scene_flow {Vobs Δa : ℝ} (ε : PosReal) (k : Disturbance Vobs Δa) (c : Command)
    {s s' : Scene} {t t' : ℝ}
    (h : (s', t') ∈ SetM.run (evolve ((robotPlant Vobs Δa).dynamics k c, CPSLib.timeODE)
      (fun (s, t) => t ≤ (ε : ℝ) ∧ (robotPlant Vobs Δa).domain k s) (s, t))) :
    sceneFields (s', t') ∈ SetM.run (evolve (motionODE (k.δa * c.a) c.r k.vObs, timeODE)
      (domain ε) (sceneFields (s, t))) := by
  refine mem_evolve_map sceneFields ?_ ?_ h
  · intro traj I hI
    exact ⟨fun t ht => hI.1 t ht, hI.2⟩
  · rintro ⟨⟨pos, dir, speed, ω, posObs⟩, t⟩ hd
    exact hd

/-! ## Trajectories of the robot -/

/-- The heading after turning by the angle `θ` from `d`. -/
def turn (θ : ℝ) (d : Vec2) : Vec2 := Real.cos θ • d + Real.sin θ • perp d

/-- The angle turned after time `t` with angular velocity `ω` that changes at rate `k`. -/
def turnAngle (ω k t : ℝ) : ℝ := ω * t + k / 2 * t ^ 2

theorem hasDerivAt_turnAngle (ω k t : ℝ) : HasDerivAt (turnAngle ω k) (ω + k * t) t := by
  have h := ((hasDerivAt_id t).const_mul ω).add ((hasDerivAt_pow 2 t).const_mul (k / 2))
  convert h using 1
  · funext y
    simp only [turnAngle, Pi.add_apply, id]
  · norm_num
    ring

theorem hasDerivAt_turn (ω k : ℝ) (d : Vec2) (t : ℝ) :
    HasDerivAt (fun t => turn (turnAngle ω k t) d)
      ((ω + k * t) • perp (turn (turnAngle ω k t) d)) t := by
  have hθ := hasDerivAt_turnAngle ω k t
  have h := (hθ.cos.smul_const d).add (hθ.sin.smul_const (perp d))
  convert h using 1
  · rfl
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [turn, perp] <;> ring

theorem continuous_turn (ω k : ℝ) (d : Vec2) : Continuous (fun t => turn (turnAngle ω k t) d) := by
  unfold turn turnAngle
  fun_prop

/-- The motion of `motionODE` from `(p, d, s, ω, o)`: the heading turns by `turnAngle`, the
position is the integral of the velocity, and the obstacle moves with constant velocity. -/
def motionTraj (a r : ℝ) (v p d o : Vec2) (s ω : ℝ) (t : ℝ) : Vec2 × Vec2 × ℝ × ℝ × Vec2 :=
  (p + ∫ τ in (0 : ℝ)..t, (s + a * τ) • turn (turnAngle ω (a / r) τ) d,
    turn (turnAngle ω (a / r) t) d, s + a * t, ω + a / r * t, o + t • v)

theorem motionTraj_zero (a r : ℝ) (v p d o : Vec2) (s ω : ℝ) :
    motionTraj a r v p d o s ω 0 = (p, d, s, ω, o) := by
  simp [motionTraj, turn, turnAngle]

theorem hasDerivAt_motionTraj (a r : ℝ) (v p d o : Vec2) (s ω t : ℝ) :
    HasDerivAt (motionTraj a r v p d o s ω)
      (motionODE a r v (motionTraj a r v p d o s ω t)) t := by
  have hcont : Continuous (fun τ : ℝ => (s + a * τ) • turn (turnAngle ω (a / r) τ) d) :=
    (continuous_const.add (continuous_const.mul continuous_id)).smul (continuous_turn ω _ d)
  have hp := (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add p
  have hd := hasDerivAt_turn ω (a / r) d t
  have hs := (hasDerivAt_const t s).add ((hasDerivAt_id t).const_mul a)
  have hw := (hasDerivAt_const t ω).add ((hasDerivAt_id t).const_mul (a / r))
  have ho := ((hasDerivAt_id t).smul_const v).const_add o
  convert hp.prodMk (hd.prodMk (hs.prodMk (hw.prodMk ho))) using 1
  · rfl
  · simp [motionODE, robotMotionODE, motionTraj]

/-- The scene that follows `motionTraj` from `s`. -/
def sceneTraj (a r : ℝ) (v : Vec2) (s : Scene) (t : ℝ) : Scene :=
  let m := motionTraj a r v s.pos s.dir s.posObs s.speed s.ω t
  ⟨m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2⟩

theorem sceneTraj_speed (a r : ℝ) (v : Vec2) (s : Scene) (t : ℝ) :
    (sceneTraj a r v s t).speed = s.speed + a * t := rfl

/-- `sceneTraj` is a flow of the robot plant for as long as the speed stays nonnegative. -/
theorem sceneTraj_evolution {Vobs Δa : ℝ} (k : Disturbance Vobs Δa) (c : Command) (s : Scene)
    (T : ℝ) (hdom : ∀ t ∈ Set.Icc 0 T, 0 ≤ s.speed + k.δa * c.a * t) :
    IsEvolution (sceneTraj (k.δa * c.a) c.r k.vObs s)
      (Evolvable.denotation ((robotPlant Vobs Δa).dynamics k c))
      ((robotPlant Vobs Δa).domain k) s T := by
  refine ⟨?_, fun t ht => hdom t ht, fun t _ => ?_⟩
  · simp [sceneTraj, motionTraj_zero]
  · exact (hasDerivAt_motionTraj (k.δa * c.a) c.r k.vObs s.pos s.dir s.posObs s.speed s.ω
      t).hasDerivWithinAt

/-! ## Continuation of the robot models -/

/-- On the robot plant some run gains a period wherever the plant is defined, if the environment
can leave the actuation exact and the controller can always brake and keep a stopped robot
stopped: a stopped robot waits a period, a moving one brakes for a period or until it stops. -/
theorem robot_gain {Vobs Δa : ℝ} (m : SimpleTimeTriggeredModel (robotPlant Vobs Δa)) (b : ℝ)
    (hb : 0 < b)
    (hEnv : ∀ k s, ∃ k' ∈ SetM.run (m.environment k s), k'.δa = 1)
    (hBrake : ∀ k c s t,
      { a := -b, ω := s.ω, r := c.r, posObs := s.posObs } ∈ SetM.run (m.controller k c s t))
    (hStay : ∀ k c s t, s.speed = 0 →
      { a := 0, ω := 0, r := c.r, posObs := s.posObs } ∈ SetM.run (m.controller k c s t))
    (hReset : ∀ k c s, m.reset k c s = adopt c s) :
    ∀ x : Config (Disturbance Vobs Δa) Command Scene,
      (robotPlant Vobs Δa).domain x.context x.state →
        ∃ y ∈ SetM.run (m.program x), x.time + m.period ≤ y.time := by
  refine m.gain_of_rank (fun x => if x.state.speed = 0 then 0 else 1) ?_
  rintro ⟨k₀, c₀, s, t₀⟩ hx
  change 0 ≤ s.speed at hx
  obtain ⟨k, hk, hδ⟩ := hEnv k₀ s
  have hε : (0 : ℝ) < m.period := m.period.2
  by_cases h0 : s.speed = 0
  · have hc := hStay k c₀ s t₀ h0
    have hEvol := sceneTraj_evolution k { a := 0, ω := 0, r := c₀.r, posObs := s.posObs }
      (adopt { a := 0, ω := 0, r := c₀.r, posObs := s.posObs } s) m.period
      (fun t _ => by simp [adopt, h0])
    rw [← hReset k] at hEvol
    exact ⟨_, m.mem_step_of_evolution _ hk hc hε.le le_rfl hEvol, Or.inl le_rfl⟩
  · have hpos : 0 < s.speed := lt_of_le_of_ne hx (Ne.symm h0)
    have hc := hBrake k c₀ s t₀
    set c : Command := { a := -b, ω := s.ω, r := c₀.r, posObs := s.posObs }
    by_cases hlong : (m.period : ℝ) ≤ s.speed / b
    · have hEvol := sceneTraj_evolution k c (adopt c s) m.period (fun t ht => by
        have h := (le_div_iff₀ hb).mp (ht.2.trans hlong)
        simp only [adopt, c, hδ]
        nlinarith)
      rw [← hReset k] at hEvol
      exact ⟨_, m.mem_step_of_evolution _ hk hc hε.le le_rfl hEvol, Or.inl le_rfl⟩
    · have hT : 0 ≤ s.speed / b := div_nonneg hx hb.le
      have hEvol := sceneTraj_evolution k c (adopt c s) (s.speed / b) (fun t ht => by
        have h := (le_div_iff₀ hb).mp ht.2
        simp only [adopt, c, hδ]
        nlinarith)
      rw [← hReset k] at hEvol
      refine ⟨_, m.mem_step_of_evolution _ hk hc hT (le_of_not_ge hlong) hEvol, Or.inr ?_⟩
      have hstop : (sceneTraj (k.δa * c.a) c.r k.vObs (m.reset k c s) (s.speed / b)).speed = 0 := by
        rw [sceneTraj_speed, hReset]
        simp only [adopt, c, hδ]
        field_simp
        ring
      simp [hstop, h0]

/-! ## The decisions of Model 1 -/

/-- A decision of Model 1 brakes on the current curve, keeps a stopped robot stopped, or takes a
new curve that passed the clearance test on some measurement. -/
theorem mem_robotController {b Ω : ℝ} {drive : SetM ℝ} {margin : ℝ → ℝ → ℝ}
    {sense : Vec2 → ℝ → SetM (Vec2 × ℝ)} {c c' : Command} {s : Scene}
    (hc : c' ∈ SetM.run (robotController b Ω drive margin sense c s)) :
    c' = { a := -b, ω := s.ω, r := c.r, posObs := s.posObs } ∨
      (s.speed = 0 ∧ c' = { a := 0, ω := 0, r := c.r, posObs := s.posObs }) ∨
      ∃ m ∈ SetM.run (sense s.pos s.speed), c'.a ∈ SetM.run drive ∧
        (-Ω ≤ c'.ω ∧ c'.ω ≤ Ω) ∧ (c'.r ≠ 0 ∧ c'.r * c'.ω = s.speed) ∧
        margin m.2 c'.a < infNorm (m.1 - c'.posObs) := by
  obtain ⟨pos, dir, speed, ω, posObs⟩ := s
  simp only [robotController, mem_run_orElse, mem_run_bind, mem_run_pure, mem_run_ite,
    mem_run_abort, mem_run_chooseFrom, mem_run_choose] at hc
  rcases hc with rfl | (⟨hs, rfl⟩ | ⟨-, -, hF, -⟩) |
    ⟨m, hm, a, ha, ω', hω, r, hr, o, -, ⟨htest, rfl⟩ | ⟨-, -, hF, -⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨hs, rfl⟩)
  · exact hF.elim
  · exact Or.inr (Or.inr ⟨m, hm, ha, hω, hr, htest⟩)
  · exact hF.elim

/-! ## Passive safety -/

/-- A region of the robot plant that every flow of `motionODE` from the decision stays in. -/
theorem staysIn_of_motion {Vobs Δa : ℝ} {ε : PosReal} {k : Disturbance Vobs Δa} {c : Command}
    {s : Scene} {region : Scene → Prop}
    (h : ∀ res ∈ SetM.run (evolve (motionODE (k.δa * c.a) c.r k.vObs, timeODE) (domain ε)
      ((s.pos, s.dir, s.speed, s.ω, s.posObs), 0)),
      region ⟨res.1.1, res.1.2.1, res.1.2.2.1, res.1.2.2.2.1, res.1.2.2.2.2⟩) :
    (robotPlant Vobs Δa).StaysIn region ε k c s := by
  rintro ⟨s₀, t₀⟩ ⟨rfl, rfl⟩ ⟨s', t'⟩ hs
  exact h _ (scene_flow ε k c hs)

/-- The obstacle's velocity in the archive's polynomial form. -/
theorem Disturbance.velocity_sq {Vobs Δa : ℝ} (k : Disturbance Vobs Δa) :
    k.vObs 0 ^ 2 + k.vObs 1 ^ 2 ≤ Vobs ^ 2 := by
  rw [← norm_sq_vec2]
  exact pow_le_pow_left₀ (norm_nonneg _) k.vObs_le 2

/-- Without actuator uncertainty the actuator delivers the commanded acceleration. -/
theorem Disturbance.δa_eq_one {Vobs : ℝ} (k : Disturbance Vobs 1) : k.δa = 1 :=
  le_antisymm k.δa_mem.2 k.δa_mem.1

/-- The archive's passive-safety invariant on a scene, for braking `b` and obstacle speed `V`. -/
def PassiveSceneInv (b V : ℝ) : Scene → Prop
  | { pos, dir, speed, posObs, .. } => PassiveInv b V pos dir posObs speed

/-- Braking with at least `b'` keeps the passive-safety invariant. -/
theorem passive_brake {Vobs Δa : ℝ} (ε : PosReal) (b b' : ℝ) (hb' : 0 < b') (hV : 0 ≤ Vobs)
    (k : Disturbance Vobs Δa) (hbrake : k.δa * -b ≤ -b') (r : ℝ) (s : Scene)
    (hs : PassiveSceneInv b' Vobs s) :
    (robotPlant Vobs Δa).StaysIn (PassiveSceneInv b' Vobs) ε k
      { a := -b, ω := s.ω, r, posObs := s.posObs } s := by
  obtain ⟨pos, dir, speed, ω, posObs⟩ := s
  obtain ⟨hs0, hd, hclear⟩ := hs
  apply staysIn_of_motion
  by_cases hpos : 0 < speed
  · exact passive_response_clearance (-b') b' Vobs ε (k.δa * -b) r hb' hV (.inl rfl) hbrake
      k.vObs pos dir posObs speed ω k.velocity_sq hd
      (by simpa [ClearanceGuard, stoppingMargin, hb'.ne'] using hclear hpos)
  · exact stopped_passive b' Vobs ε (k.δa * -b) r k.vObs (hbrake.trans (by linarith))
      ((pos, dir, speed, ω, posObs), 0) ⟨le_antisymm (le_of_not_gt hpos) hs0, hd⟩

/-- A stopped robot that stays stopped keeps the passive-safety invariant. -/
theorem passive_stay {Vobs Δa : ℝ} (ε : PosReal) (b' : ℝ) (k : Disturbance Vobs Δa) (r : ℝ)
    (s : Scene) (hs : PassiveSceneInv b' Vobs s) (h0 : s.speed = 0) :
    (robotPlant Vobs Δa).StaysIn (PassiveSceneInv b' Vobs) ε k
      { a := 0, ω := 0, r, posObs := s.posObs } { s with ω := 0 } := by
  obtain ⟨pos, dir, speed, ω, posObs⟩ := s
  obtain ⟨-, hd, -⟩ := hs
  dsimp only at h0
  subst h0
  apply staysIn_of_motion
  exact stopped_passive b' Vobs ε (k.δa * 0) r k.vObs (by simp)
    ((pos, dir, 0, 0, posObs), 0) ⟨rfl, hd⟩

/-- Passive safety from the invariant. -/
theorem passiveSafe_of_inv {b V : ℝ} (hb : 0 < b) (hV : 0 ≤ V) {s : Scene}
    (h : PassiveSceneInv b V s) : 0 < s.speed → 0 < ‖s.pos - s.posObs‖ := fun hpos =>
  (norm_sub_pos_iff _ _).mpr (passive_separated b V hb hV _ _ _ _ h hpos)

/-- The invariant keeps the robot's speed nonnegative. -/
theorem PassiveSceneInv.nonneg {b V : ℝ} {s : Scene} (h : PassiveSceneInv b V s) :
    0 ≤ s.speed := by
  obtain ⟨⟩ := s
  exact h.1

/-- The safety argument of the dynamic-window loop with the passive-safety invariant for braking
`b'`: braking and staying keep it, so only the new curves need an argument. -/
theorem dynamicWindow_passive_safety {b b' Ω Vobs Δa : ℝ} {ε : PosReal} {drive : SetM ℝ}
    {margin : ℝ → ℝ → ℝ} {sense : Vec2 → ℝ → SetM (Vec2 × ℝ)} (hb' : 0 < b') (hV : 0 ≤ Vobs)
    (hbrake : ∀ k : Disturbance Vobs Δa, k.δa * -b ≤ -b')
    (hcurve : ∀ (k : Disturbance Vobs Δa) (s : Scene) (c : Command), PassiveSceneInv b' Vobs s →
      (∃ m ∈ SetM.run (sense s.pos s.speed), c.a ∈ SetM.run drive ∧
        margin m.2 c.a < infNorm (m.1 - c.posObs)) →
      (robotPlant Vobs Δa).StaysIn (PassiveSceneInv b' Vobs) ε k c (adopt c s)) :
    (dynamicWindow b Ω Vobs Δa ε drive margin sense).Safety
      (fun _ _ s => PassiveSceneInv b' Vobs s) where
  environment _ _ _ h _ _ := h
  controller k c s t hs c' hc' := by
    rcases mem_robotController hc' with rfl | ⟨h0, rfl⟩ | ⟨m, hm, ha, -, -, htest⟩
    · exact passive_brake ε b b' hb' hV k (hbrake k) c.r s hs
    · exact passive_stay ε b' k c.r s hs h0
    · exact hcurve k s c' hs ⟨m, hm, ha, htest⟩

/-- A new curve whose clearance guard holds at the true position and speed keeps the
passive-safety invariant, if the actuator delivers at most `M`. -/
theorem passive_curve {Vobs Δa : ℝ} (ε : PosReal) (M b' : ℝ) (hb' : 0 < b') (hV : 0 ≤ Vobs)
    (hM : M = -b' ∨ 0 ≤ M) (k : Disturbance Vobs Δa) (c : Command) (s : Scene)
    (hs : PassiveSceneInv b' Vobs s) (ha : k.δa * c.a ≤ M)
    (hguard : ClearanceGuard M b' Vobs ε s.pos c.posObs s.speed) :
    (robotPlant Vobs Δa).StaysIn (PassiveSceneInv b' Vobs) ε k c (adopt c s) := by
  obtain ⟨pos, dir, speed, ω, posObs⟩ := s
  obtain ⟨-, hd, -⟩ := hs
  apply staysIn_of_motion
  exact passive_response_clearance M b' Vobs ε (k.δa * c.a) c.r hb' hV hM ha k.vObs pos dir
    c.posObs speed c.ω k.velocity_sq hd hguard

/-! ## Continuation of the dynamic-window loop -/

/-- A unit heading. -/
def e₀ : Vec2 := EuclideanSpace.single 0 1

theorem norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

/-- A context in which the obstacle stands still and the actuator is exact. -/
def calm {Vobs Δa : ℝ} (hV : 0 ≤ Vobs) (hΔa : Δa ≤ 1) : Disturbance Vobs Δa :=
  ⟨0, 1, by simpa using hV, hΔa, le_rfl⟩

theorem robotController_brake {b Ω : ℝ} {drive : SetM ℝ} {margin : ℝ → ℝ → ℝ}
    {sense : Vec2 → ℝ → SetM (Vec2 × ℝ)} {c : Command} {s : Scene} :
    { a := -b, ω := s.ω, r := c.r, posObs := s.posObs } ∈
      SetM.run (robotController b Ω drive margin sense c s) := by
  obtain ⟨⟩ := s
  simp [robotController]

theorem robotController_stay {b Ω : ℝ} {drive : SetM ℝ} {margin : ℝ → ℝ → ℝ}
    {sense : Vec2 → ℝ → SetM (Vec2 × ℝ)} {c : Command} {s : Scene} (h0 : s.speed = 0) :
    { a := 0, ω := 0, r := c.r, posObs := s.posObs } ∈
      SetM.run (robotController b Ω drive margin sense c s) := by
  obtain ⟨pos, dir, speed, ω, posObs⟩ := s
  dsimp only at h0
  subst h0
  simp [robotController]

/-- Wherever the robot does not drive backwards, runs of the dynamic-window loop continue:
every decision can start its flow, and some run gains a period (`robot_gain`). -/
theorem dynamicWindow_timeLockFree (b Ω Vobs Δa : ℝ) (ε : PosReal) (drive : SetM ℝ)
    (margin : ℝ → ℝ → ℝ) (sense : Vec2 → ℝ → SetM (Vec2 × ℝ)) (hb : 0 < b) (hV : 0 ≤ Vobs)
    (hΔa : Δa ≤ 1) {x : Config (Disturbance Vobs Δa) Command Scene} (hx : 0 ≤ x.state.speed) :
    (dynamicWindow b Ω Vobs Δa ε drive margin sense).TimeLockFree x :=
  (dynamicWindow b Ω Vobs Δa ε drive margin sense).timeLockFree_of_uniform ε.2
    (robot_gain _ b hb (fun _ _ => ⟨calm hV hΔa, mem_choose, rfl⟩)
      (fun _ _ _ _ => robotController_brake) (fun _ _ _ _ h0 => robotController_stay h0)
      (fun _ _ _ => rfl))
    (fun _ _ _ _ => hx)

/-! ## Obstacle avoidance -/

/-- A command, for configurations that need one. -/
def command₀ : Command := ⟨0, 0, 1, 0⟩

theorem initial_example : Initial ⟨e₀, e₀, 0, 0, 0⟩ := ⟨rfl, by simp [norm_e₀], norm_e₀⟩

theorem passiveSafe_counter : ¬ PassiveSafe ⟨0, e₀, 1, 0, 0⟩ := fun h => by
  simpa using h one_pos

theorem passive_initial_inv {b V : ℝ} {s : Scene} (h : Initial s) : PassiveSceneInv b V s := by
  obtain ⟨pos, dir, speed, ω, posObs⟩ := s
  obtain ⟨rfl, -, hd⟩ := h
  exact ⟨le_rfl, (unitDirection_iff dir).mp hd, fun h => (lt_irrefl 0 h).elim⟩

/-! ### Model 2: static safety -/

/-- The archive's static-safety invariant on a scene. -/
def StaticSceneInv (b : ℝ) : Scene → Prop
  | { pos, dir, speed, posObs, .. } => StaticInv b pos dir posObs speed

theorem staticSafety_safety (A b Ω : ℝ) (ε : PosReal) (hB : Bounds A b 0 ε) :
    (staticSafety A b Ω ε).Safety (fun _ _ s => StaticSceneInv b s) where
  environment _ _ _ h _ _ := h
  controller k c s t hs c' hc' := by
    have hδ := k.δa_eq_one
    have hv : k.vObs = 0 := norm_le_zero_iff.mp k.vObs_le
    change c' ∈ SetM.run (robotController b Ω (pure A)
      (fun speed _ => stoppingMargin A b 0 ε speed) exact c s) at hc'
    obtain ⟨pos, dir, speed, ω, posObs⟩ := s
    obtain ⟨hs0, hd, hclear⟩ := hs
    rcases mem_robotController hc' with rfl | ⟨h0, rfl⟩ | ⟨m, hm, ha, -, -, htest⟩
    · apply staysIn_of_motion
      rw [hv, hδ, one_mul]
      exact response_clearance b ε (-b) c.r hB.2.1 (.inl rfl) pos dir posObs speed ω hd
        (by simpa [ClearanceGuard, stoppingMargin, hB.2.1.ne'] using hclear)
    · dsimp only at h0
      subst h0
      apply staysIn_of_motion
      rw [hv, hδ, one_mul]
      exact response_clearance b ε 0 c.r hB.2.1 (.inr le_rfl) pos dir posObs 0 0 hd
        (by simpa [ClearanceGuard, stoppingMargin, stopDist] using hclear)
    · obtain rfl : m = (pos, speed) := hm
      have ha' : c'.a = A := ha
      apply staysIn_of_motion
      rw [hv, hδ, one_mul, ha']
      exact response_clearance b ε A c'.r hB.2.1 (.inr hB.1) pos dir c'.posObs speed c'.ω hd
        htest

/-- Journal Theorem 1 / archive "Theorem 1: Static safety". -/
theorem staticSafety_verified (A b Ω : ℝ) (ε : PosReal) (hBounds : Bounds A b 0 ε) :
    (staticSafety A b Ω ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => Separated x.state) := by
  have hInit : ∀ s : Scene, Initial s → StaticSceneInv b s := by
    rintro ⟨pos, dir, speed, ω, posObs⟩ ⟨rfl, hsep, hd⟩
    refine ⟨le_rfl, (unitDirection_iff dir).mp hd, ?_⟩
    simpa [stopDist] using (infNorm_pos_iff_distanceSq pos posObs).mpr
      ((norm_sub_pos_iff pos posObs).mp hsep)
  have hInv := fun x (hx : Initial x.state) => (staticSafety_safety A b Ω ε hBounds).ensures x
    (hInit _ hx)
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, ?_⟩
  · obtain ⟨k, c, ⟨pos, dir, speed, ω, posObs⟩, t⟩ := y
    exact (norm_sub_pos_iff _ _).mpr (static_separated b hBounds.2.1 _ _ _ _ (hInv x hx _ hy))
  · have h := hInv x hx y hy
    obtain ⟨k, c, ⟨pos, dir, speed, ω, posObs⟩, t⟩ := y
    exact dynamicWindow_timeLockFree b Ω 0 1 ε (pure A)
      (fun speed _ => stoppingMargin A b 0 ε speed) exact hBounds.2.1 le_rfl le_rfl h.1
  · exact ⟨⟨calm le_rfl le_rfl, command₀, ⟨e₀, e₀, 0, 0, 0⟩, 0⟩,
      ⟨calm le_rfl le_rfl, command₀, ⟨0, e₀, 0, 0, 0⟩, 0⟩, initial_example, by simp [Separated]⟩

/-! ### Model 3: passive safety -/

theorem passiveSafety_safety (A b Vobs Ω : ℝ) (ε : PosReal) (hB : Bounds A b Vobs ε) :
    (passiveSafety A b Vobs Ω ε).Safety (fun _ _ s => PassiveSceneInv b Vobs s) :=
  dynamicWindow_passive_safety hB.2.1 hB.2.2.1 (fun k => by rw [k.δa_eq_one, one_mul])
    fun k s c hs ⟨m, hm, ha, htest⟩ => by
      obtain rfl : m = (s.pos, s.speed) := hm
      have ha' : c.a = A := ha
      exact passive_curve ε A b hB.2.1 hB.2.2.1 (.inr hB.1) k c s hs
        (by rw [k.δa_eq_one, one_mul, ha']) htest

/-- Journal Theorem 2 / archive "Theorem 2: Passive safety". -/
theorem passiveSafety_verified (A b Vobs Ω : ℝ) (ε : PosReal) (hBounds : Bounds A b Vobs ε) :
    (passiveSafety A b Vobs Ω ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state) where
  safe x hx y hy := passiveSafe_of_inv hBounds.2.1 hBounds.2.2.1
    ((passiveSafety_safety A b Vobs Ω ε hBounds).ensures x (passive_initial_inv hx) y hy)
  timeLockFree x hx y hy := dynamicWindow_timeLockFree b Ω Vobs 1 ε (pure A)
    (fun speed _ => stoppingMargin A b Vobs ε speed) exact hBounds.2.1 hBounds.2.2.1 le_rfl
    ((passiveSafety_safety A b Vobs Ω ε hBounds).ensures x (passive_initial_inv hx) y hy).nonneg
  nontrivial := ⟨⟨calm hBounds.2.2.1 le_rfl, command₀, ⟨e₀, e₀, 0, 0, 0⟩, 0⟩,
    ⟨calm hBounds.2.2.1 le_rfl, command₀, ⟨0, e₀, 1, 0, 0⟩, 0⟩, initial_example,
    passiveSafe_counter⟩

/-! ### Model 4: passive-friendly safety -/

/-- The archive's passive-friendly invariant on a scene, with the obstacle's margin `C`. -/
def FriendlySceneInv (b V C : ℝ) : Scene → Prop
  | { pos, dir, speed, posObs, .. } => FriendlyInv b V C pos dir posObs speed

theorem passiveFriendlySafety_safety (A b bObs τ Vobs Ω : ℝ) (ε : PosReal)
    (hB : Bounds A b Vobs ε) :
    (passiveFriendlySafety A b bObs τ Vobs Ω ε).Safety
      (fun _ _ s => FriendlySceneInv b Vobs (friendlyMargin bObs τ Vobs) s) where
  environment _ _ _ h _ _ := h
  controller k c s t hs c' hc' := by
    have hδ := k.δa_eq_one
    change c' ∈ SetM.run (robotController b Ω (pure A)
      (fun speed _ => stoppingMargin A b Vobs ε speed + friendlyMargin bObs τ Vobs) exact c s)
      at hc'
    obtain ⟨pos, dir, speed, ω, posObs⟩ := s
    obtain ⟨hs0, hd, hclear⟩ := hs
    rcases mem_robotController hc' with rfl | ⟨h0, rfl⟩ | ⟨m, hm, ha, -, -, htest⟩
    · apply staysIn_of_motion
      rw [hδ, one_mul]
      by_cases hpos : 0 < speed
      · exact friendly_clearance (-b) b Vobs ε (-b) c.r _ hB.2.1 hB.2.2.1 (.inl rfl) le_rfl
          k.vObs pos dir posObs speed ω k.velocity_sq hd
          (by simpa [stoppingMargin, hB.2.1.ne'] using hclear hpos)
      · exact stopped_friendly b Vobs _ ε (-b) c.r k.vObs (by linarith [hB.2.1])
          ((pos, dir, speed, ω, posObs), 0) ⟨le_antisymm (le_of_not_gt hpos) hs0, hd⟩
    · dsimp only at h0
      subst h0
      apply staysIn_of_motion
      rw [hδ, one_mul]
      exact stopped_friendly b Vobs _ ε 0 c.r k.vObs le_rfl ((pos, dir, 0, 0, posObs), 0)
        ⟨rfl, hd⟩
    · obtain rfl : m = (pos, speed) := hm
      have ha' : c'.a = A := ha
      apply staysIn_of_motion
      rw [hδ, one_mul, ha']
      exact friendly_clearance A b Vobs ε A c'.r _ hB.2.1 hB.2.2.1 (.inr hB.1) le_rfl k.vObs pos
        dir c'.posObs speed c'.ω k.velocity_sq hd htest

/-- Journal Theorem 3 / archive "Theorem 3: Passive Friendly Safety". -/
theorem passiveFriendlySafety_verified (A b bObs τ Vobs Ω : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hτ : 0 ≤ τ) (hbObs : 0 < bObs) :
    (passiveFriendlySafety A b bObs τ Vobs Ω ε).Verified
      (pre := fun x => FriendlyInitial bObs τ Vobs x.state)
      (post := fun x => PassiveFriendlySafe bObs τ Vobs ε x.context.vObs x.state) := by
  obtain ⟨hA, hb, hV, hε⟩ := hBounds
  have hC := friendlyMargin_nonneg hbObs hτ hV
  have hInit : ∀ s : Scene, FriendlyInitial bObs τ Vobs s →
      FriendlySceneInv b Vobs (friendlyMargin bObs τ Vobs) s := by
    rintro ⟨pos, dir, speed, ω, posObs⟩ ⟨rfl, -, hd⟩
    exact ⟨le_rfl, (unitDirection_iff dir).mp hd, fun h => (lt_irrefl 0 h).elim⟩
  have hInv := fun x (hx : FriendlyInitial bObs τ Vobs x.state) =>
    (passiveFriendlySafety_safety A b bObs τ Vobs Ω ε ⟨hA, hb, hV, hε⟩).ensures x (hInit _ hx)
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, ?_⟩
  · have h := hInv x hx y hy
    obtain ⟨k, c, ⟨pos, dir, speed, ω, posObs⟩, t⟩ := y
    obtain ⟨hs0, -, hclear⟩ := h
    refine ⟨fun hpos => ?_, fun speedObs dirObs hso hdir hgap => ?_⟩
    · have hstop : 0 ≤ stopDist b speed := div_nonneg (sq_nonneg _) (by positivity)
      have hmove : 0 ≤ Vobs * speed / b := div_nonneg (mul_nonneg hV hs0) hb.le
      exact (lt_norm_sub_iff hC _ _).mpr
        (clearance_sq _ _ _ hC (by linarith [hclear hpos]))
    · obtain ⟨res, hres, hsep, hstop⟩ := obstacle_friendly_stop bObs τ Vobs ε pos posObs k.vObs
        dirObs speedObs hbObs hτ hV hε k.velocity_sq (hso ▸ norm_nonneg _)
        (by rw [hso, norm_sq_vec2]) hdir ((lt_norm_sub_iff hC _ _).mp hgap)
      exact ⟨res, hres, (norm_sub_pos_iff _ _).mpr hsep, hstop⟩
  · have h := hInv x hx y hy
    obtain ⟨k, c, ⟨pos, dir, speed, ω, posObs⟩, t⟩ := y
    exact dynamicWindow_timeLockFree b Ω Vobs 1 ε (pure A)
      (fun speed _ => stoppingMargin A b Vobs ε speed + friendlyMargin bObs τ Vobs) exact hb hV
      le_rfl h.1
  · refine ⟨⟨calm hV le_rfl, command₀, ⟨0, e₀, 0, 0, (friendlyMargin bObs τ Vobs + 1) • e₀⟩, 0⟩,
      ⟨calm hV le_rfl, command₀, ⟨0, e₀, 1, 0, 0⟩, 0⟩, ⟨rfl, ?_, norm_e₀⟩, fun h => ?_⟩
    · simp only [infNorm, e₀, zero_sub, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_eq_same,
        smul_eq_mul, mul_one, neg_add_rev, ne_eq, one_ne_zero, not_false_eq_true,
        PiLp.single_eq_of_ne, mul_zero, neg_zero, abs_zero, abs_nonneg, sup_of_le_left]
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    · have h1 := h.1 one_pos
      simp at h1
      linarith

/-! ### Model 7: actual acceleration -/

theorem actualAcceleration_safety (A b Vobs Ω : ℝ) (ε : PosReal) (hB : Bounds A b Vobs ε) :
    (actualAcceleration A b Vobs Ω ε).Safety (fun _ _ s => PassiveSceneInv b Vobs s) :=
  dynamicWindow_passive_safety hB.2.1 hB.2.2.1 (fun k => by rw [k.δa_eq_one, one_mul])
    fun k s c hs ⟨m, hm, ha, htest⟩ => by
      obtain rfl : m = (s.pos, s.speed) := hm
      obtain ⟨ha1, -⟩ := ha
      obtain ⟨pos, dir, speed, ω, posObs⟩ := s
      obtain ⟨hs0, hd, -⟩ := hs
      apply staysIn_of_motion
      rw [k.δa_eq_one, one_mul]
      exact actual_clearance b Vobs ε c.a c.r hB.2.1 hB.2.2.1 ε.2 ha1 k.vObs pos dir c.posObs
        speed c.ω hs0 k.velocity_sq hd htest

/-- Journal Theorem 5 / archive "Passive safety with actual acceleration". -/
theorem actualAcceleration_verified (A b Vobs Ω : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) :
    (actualAcceleration A b Vobs Ω ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state) where
  safe x hx y hy := passiveSafe_of_inv hBounds.2.1 hBounds.2.2.1
    ((actualAcceleration_safety A b Vobs Ω ε hBounds).ensures x (passive_initial_inv hx) y hy)
  timeLockFree x hx y hy :=
    dynamicWindow_timeLockFree b Ω Vobs 1 ε (chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ A})
      (fun speed a => actualMargin b Vobs ε speed a) exact hBounds.2.1 hBounds.2.2.1 le_rfl
    ((actualAcceleration_safety A b Vobs Ω ε hBounds).ensures x (passive_initial_inv hx) y
      hy).nonneg
  nontrivial := ⟨⟨calm hBounds.2.2.1 le_rfl, command₀, ⟨e₀, e₀, 0, 0, 0⟩, 0⟩,
    ⟨calm hBounds.2.2.1 le_rfl, command₀, ⟨0, e₀, 1, 0, 0⟩, 0⟩, initial_example,
    passiveSafe_counter⟩

/-! ### Model 8: location uncertainty -/

theorem locationUncertainty_safety (A b Vobs Ω Δp : ℝ) (ε : PosReal) (hB : Bounds A b Vobs ε)
    (hΔp : 0 ≤ Δp) :
    (locationUncertainty A b Vobs Ω Δp ε).Safety (fun _ _ s => PassiveSceneInv b Vobs s) :=
  dynamicWindow_passive_safety hB.2.1 hB.2.2.1 (fun k => by rw [k.δa_eq_one, one_mul])
    fun k s c hs ⟨m, hm, ha, htest⟩ => by
      obtain ⟨pm, sm⟩ := m
      simp only [locate, mem_run_bind, mem_run_chooseFrom, mem_run_pure, Prod.mk.injEq] at hm
      obtain ⟨p', hp', rfl, rfl⟩ := hm
      have ha' : c.a = A := ha
      refine passive_curve ε A b hB.2.1 hB.2.2.1 (.inr hB.1) k c s hs
        (by rw [k.δa_eq_one, one_mul, ha']) ?_
      exact location_safe A b Vobs ε Δp s.pos pm c.posObs s.speed hΔp
        (by rw [← norm_sub_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hp' 2) htest

/-- Journal Theorem 6 / archive "Passive safety despite location uncertainty". -/
theorem locationUncertainty_verified (A b Vobs Ω Δp : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hΔp : 0 ≤ Δp) :
    (locationUncertainty A b Vobs Ω Δp ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state) where
  safe x hx y hy := passiveSafe_of_inv hBounds.2.1 hBounds.2.2.1
    ((locationUncertainty_safety A b Vobs Ω Δp ε hBounds hΔp).ensures x (passive_initial_inv hx)
      y hy)
  timeLockFree x hx y hy := dynamicWindow_timeLockFree b Ω Vobs 1 ε (pure A)
    (fun speed _ => stoppingMargin A b Vobs ε speed + Δp) (locate Δp) hBounds.2.1 hBounds.2.2.1
    le_rfl ((locationUncertainty_safety A b Vobs Ω Δp ε hBounds hΔp).ensures x
      (passive_initial_inv hx) y hy).nonneg
  nontrivial := ⟨⟨calm hBounds.2.2.1 le_rfl, command₀, ⟨e₀, e₀, 0, 0, 0⟩, 0⟩,
    ⟨calm hBounds.2.2.1 le_rfl, command₀, ⟨0, e₀, 1, 0, 0⟩, 0⟩, initial_example,
    passiveSafe_counter⟩

/-! ### Model 9: actuator uncertainty -/

theorem actuatorUncertainty_safety (A b Vobs Ω Δa : ℝ) (ε : PosReal) (hB : Bounds A b Vobs ε)
    (hΔa : 0 < Δa) :
    (actuatorUncertainty A b Vobs Ω Δa ε).Safety
      (fun _ _ s => PassiveSceneInv (b * Δa) Vobs s) :=
  dynamicWindow_passive_safety (mul_pos hB.2.1 hΔa) hB.2.2.1
    (fun k => by nlinarith [k.δa_mem.1, hB.2.1])
    fun k s c hs ⟨m, hm, ha, htest⟩ => by
      obtain rfl : m = (s.pos, s.speed) := hm
      have ha' : c.a = A := ha
      exact passive_curve ε A (b * Δa) (mul_pos hB.2.1 hΔa) hB.2.2.1 (.inr hB.1) k c s hs
        (by rw [ha']; nlinarith [k.δa_mem.2, hB.1]) htest

/-- Journal Theorem 7 / archive "Passive safety despite actuator perturbation". -/
theorem actuatorUncertainty_verified (A b Vobs Ω Δa : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hΔa : 0 < Δa) (hΔa1 : Δa ≤ 1) :
    (actuatorUncertainty A b Vobs Ω Δa ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state) where
  safe x hx y hy := passiveSafe_of_inv (mul_pos hBounds.2.1 hΔa) hBounds.2.2.1
    ((actuatorUncertainty_safety A b Vobs Ω Δa ε hBounds hΔa).ensures x (passive_initial_inv hx)
      y hy)
  timeLockFree x hx y hy := dynamicWindow_timeLockFree b Ω Vobs Δa ε (pure A)
    (fun speed _ => stoppingMargin A (b * Δa) Vobs ε speed) exact hBounds.2.1 hBounds.2.2.1
    hΔa1 ((actuatorUncertainty_safety A b Vobs Ω Δa ε hBounds hΔa).ensures x
      (passive_initial_inv hx) y hy).nonneg
  nontrivial := ⟨⟨calm hBounds.2.2.1 hΔa1, command₀, ⟨e₀, e₀, 0, 0, 0⟩, 0⟩,
    ⟨calm hBounds.2.2.1 hΔa1, command₀, ⟨0, e₀, 1, 0, 0⟩, 0⟩, initial_example,
    passiveSafe_counter⟩

/-! ### Model 10: velocity uncertainty -/

theorem velocityUncertainty_safety (A b Vobs Ω Δs : ℝ) (ε : PosReal) (hB : Bounds A b Vobs ε) :
    (velocityUncertainty A b Vobs Ω Δs ε).Safety (fun _ _ s => PassiveSceneInv b Vobs s) :=
  dynamicWindow_passive_safety hB.2.1 hB.2.2.1 (fun k => by rw [k.δa_eq_one, one_mul])
    fun k s c hs ⟨m, hm, ha, htest⟩ => by
      obtain ⟨pm, sm⟩ := m
      simp only [IJRR17.sense, mem_run_bind, mem_run_chooseFrom, mem_run_pure,
        Prod.mk.injEq] at hm
      obtain ⟨s', ⟨-, hs', -⟩, rfl, rfl⟩ := hm
      have ha' : c.a = A := ha
      refine passive_curve ε A b hB.2.1 hB.2.2.1 (.inr hB.1) k c s hs
        (by rw [k.δa_eq_one, one_mul, ha']) ?_
      exact (stoppingMargin_speed_mono A b Vobs ε s.speed _ hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.le
        hs.nonneg (by dsimp only; linarith)).trans_lt htest

/-- Journal Theorem 8 / archive "Passive safety despite velocity uncertainty". -/
theorem velocityUncertainty_verified (A b Vobs Ω Δs : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hΔs : 0 ≤ Δs) :
    (velocityUncertainty A b Vobs Ω Δs ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state) where
  safe x hx y hy := passiveSafe_of_inv hBounds.2.1 hBounds.2.2.1
    ((velocityUncertainty_safety A b Vobs Ω Δs ε hBounds).ensures x (passive_initial_inv hx) y
      hy)
  timeLockFree x hx y hy := dynamicWindow_timeLockFree b Ω Vobs 1 ε (pure A)
    (fun speed _ => stoppingMargin A b Vobs ε speed) (IJRR17.sense Δs) hBounds.2.1
    hBounds.2.2.1 le_rfl ((velocityUncertainty_safety A b Vobs Ω Δs ε hBounds).ensures x
      (passive_initial_inv hx) y hy).nonneg
  nontrivial := ⟨⟨calm hBounds.2.2.1 le_rfl, command₀, ⟨e₀, e₀, 0, 0, 0⟩, 0⟩,
    ⟨calm hBounds.2.2.1 le_rfl, command₀, ⟨0, e₀, 1, 0, 0⟩, 0⟩, initial_example,
    passiveSafe_counter⟩

/-! ### Model 11: asynchronous obstacle control

The archive's invariant for the flow of a cycle reads the time since the decision: an accelerating
robot keeps its clearance only for what is left of the period. The flow goes on after an interrupt
from the time where it stopped, so one cycle is proved directly, over the segments of its flow
(`interruptedFlow_induction`), instead of with `SimpleTimeTriggeredModel.Safety`, whose invariant
does not read that time. -/

/-- The archive's remaining-reaction-time invariant on a scene, for the actual acceleration `a`
and the time `t` since the decision. -/
def ReactionSceneInv (A b V ε a : ℝ) (s : Scene) (t : ℝ) : Prop :=
  ReactionInv A b V ε a s.pos s.dir s.posObs s.speed s.ω t

/-- One segment of the flow of Model 11 keeps the remaining-reaction-time invariant. -/
theorem reaction_segment (A b Vobs : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ Vobs)
    (k : Disturbance Vobs 1) (c : Command) (s s' : Scene) (d d' : ℝ)
    (hs : ReactionSceneInv A b Vobs ε c.a s d)
    (h : (s', d') ∈ SetM.run (evolve ((robotPlant Vobs 1).dynamics k c, CPSLib.timeODE)
      (fun (s, t) => t ≤ ε ∧ (robotPlant Vobs 1).domain k s) (s, d))) :
    ReactionSceneInv A b Vobs ε c.a s' d' := by
  have h' := scene_flow ε k c h
  rw [k.δa_eq_one, one_mul] at h'
  exact reaction_preserved A b Vobs ε c.a c.r hA hb hV k.vObs k.velocity_sq
    (sceneFields (s, d)) hs (sceneFields (s', d')) h'

/-- One cycle of Model 11 keeps the passive-safety invariant. -/
theorem asynchronous_step (A b Vobs Ω : ℝ) (ε : PosReal) (hB : Bounds A b Vobs ε)
    (x : Config (Disturbance Vobs 1) Command Scene) (hx : PassiveSceneInv b Vobs x.state) :
    ∀ y ∈ SetM.run ((asynchronous A b Vobs Ω ε).step x), PassiveSceneInv b Vobs y.state := by
  obtain ⟨hA, hb, hV, hε⟩ := hB
  intro y hy
  simp only [HybridModel.step, mem_run_bind, mem_run_pure, Prod.exists] at hy
  obtain ⟨k, -, c, hc, k', s, d, hf, rfl⟩ := hy
  change c ∈ SetM.run (robotController b Ω (pure A)
    (fun speed _ => stoppingMargin A b Vobs ε speed) exact x.command x.state) at hc
  have hstart : ReactionSceneInv A b Vobs ε c.a (adopt c x.state) 0 := by
    obtain ⟨k₀, c₀, ⟨pos, dir, speed, ω, posObs⟩, t₀⟩ := x
    obtain ⟨hs0, hd, hclear⟩ := hx
    rcases mem_robotController hc with rfl | ⟨h0, rfl⟩ | ⟨m, hm, ha, -, -, htest⟩
    · exact ⟨hs0, hd, hε.le, Or.inl ⟨rfl, hclear⟩⟩
    · exact ⟨hs0, hd, hε.le, Or.inr (Or.inl ⟨rfl, h0⟩)⟩
    · obtain rfl : m = (pos, speed) := hm
      have ha' : c.a = A := ha
      obtain ⟨i, σ, hσ, hmargin⟩ := signed_witness _ _ htest
      refine ⟨hs0, hd, hε.le, Or.inr (Or.inr ⟨ha', i, σ, hσ, ?_⟩)⟩
      simp only [adopt, passiveResponse, stoppingMargin, sub_zero, PiLp.sub_apply] at hmargin ⊢
      linarith
  have hP := (asynchronous A b Vobs Ω ε).interruptedFlow_induction
    (fun _ s' d' => ReactionSceneInv A b Vobs ε c.a s' d') ?_ ?_ k' s d hf
  · exact reaction_passive A b Vobs ε c.a hA hb hV _ _ _ _ _ _ hP
  · intro s' d' hs'
    rw [SimpleTimeTriggeredModel.flow_def] at hs'
    exact reaction_segment A b Vobs ε hA hb hV k c _ s' 0 d' hstart hs'
  · intro k₁ s₁ d₁ hP₁ k₂ _ s₂ d₂ hs₂
    rw [SimpleTimeTriggeredModel.flow_def] at hs₂
    exact reaction_segment A b Vobs ε hA hb hV k₂ c s₁ s₂ d₁ d₂ hP₁ hs₂

/-- A run of Model 11 goes on from every state of the domain. -/
theorem asynchronous_timeLockFree (A b Vobs Ω : ℝ) (ε : PosReal) (hb : 0 < b) (hV : 0 ≤ Vobs)
    {x : Config (Disturbance Vobs 1) Command Scene} (hx : 0 ≤ x.state.speed) :
    (asynchronous A b Vobs Ω ε).TimeLockFree x := by
  have hEnv : ∀ k s, ∃ k' ∈ SetM.run ((asynchronous A b Vobs Ω ε).environment k s), k'.δa = 1 :=
    fun _ _ => ⟨calm hV le_rfl, mem_choose, rfl⟩
  have hBrake : ∀ k c s t, { a := -b, ω := s.ω, r := c.r, posObs := s.posObs } ∈
      SetM.run ((asynchronous A b Vobs Ω ε).controller k c s t) :=
    fun _ c s _ => by
      change _ ∈ SetM.run (robotController b Ω (pure A)
        (fun speed _ => stoppingMargin A b Vobs ε speed) exact c s)
      exact robotController_brake
  have hStay : ∀ k c s t, s.speed = 0 → { a := 0, ω := 0, r := c.r, posObs := s.posObs } ∈
      SetM.run ((asynchronous A b Vobs Ω ε).controller k c s t) :=
    fun _ c s _ h0 => by
      change _ ∈ SetM.run (robotController b Ω (pure A)
        (fun speed _ => stoppingMargin A b Vobs ε speed) exact c s)
      exact robotController_stay h0
  have hReset : ∀ k c s, (asynchronous A b Vobs Ω ε).reset k c s = adopt c s :=
    fun _ _ _ => rfl
  exact (asynchronous A b Vobs Ω ε).timeLockFree_of_uniform ε.2
    (robot_gain _ b hb hEnv hBrake hStay hReset) (fun _ _ _ _ => hx) (fun _ _ _ h _ _ => h)

/-- Journal Theorem 9 / archive "Passive safety for asynchronous controllers". -/
theorem asynchronous_verified (A b Vobs Ω : ℝ) (ε : PosReal) (hBounds : Bounds A b Vobs ε) :
    (asynchronous A b Vobs Ω ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state) where
  safe x hx y hy := passiveSafe_of_inv hBounds.2.1 hBounds.2.2.1
    ((asynchronous A b Vobs Ω ε).program_invariant (fun x => PassiveSceneInv b Vobs x.state)
      (asynchronous_step A b Vobs Ω ε hBounds) x (passive_initial_inv hx) y hy)
  timeLockFree x hx y hy := asynchronous_timeLockFree A b Vobs Ω ε hBounds.2.1 hBounds.2.2.1
    ((asynchronous A b Vobs Ω ε).program_invariant (fun x => PassiveSceneInv b Vobs x.state)
      (asynchronous_step A b Vobs Ω ε hBounds) x (passive_initial_inv hx) y hy).nonneg
  nontrivial := ⟨⟨calm hBounds.2.2.1 le_rfl, command₀, ⟨e₀, e₀, 0, 0, 0⟩, 0⟩,
    ⟨calm hBounds.2.2.1 le_rfl, command₀, ⟨0, e₀, 1, 0, 0⟩, 0⟩, initial_example,
    passiveSafe_counter⟩

/-! ### Model 6: passive orientation safety -/

/-- The fields of an orientation scene, in the order of the `Defs` orientation ODE. -/
def orientationFields : OrientationScene × ℝ → (Vec2 × Vec2 × Vec2 × ℝ × ℝ × ℝ) × ℝ
  | ({ pos, dir, speed, ω, posObs, β }, t) => ((pos, dir, posObs, speed, ω, β), t)

/-- A flow of the orientation plant is a flow of the `Defs` orientation ODE. -/
theorem orientation_flow {Vobs : ℝ} (ε : PosReal) (k : Disturbance Vobs 1)
    (c : OrientationCommand) {s s' : OrientationScene} {t t' : ℝ}
    (h : (s', t') ∈ SetM.run (evolve ((orientationPlant Vobs).dynamics k c, CPSLib.timeODE)
      (fun (s, t) => t ≤ (ε : ℝ) ∧ (orientationPlant Vobs).domain k s) (s, t))) :
    orientationFields (s', t') ∈ SetM.run (evolve
      (_root_.IJRR17.orientationODE (k.δa * c.a) c.r k.vObs, timeODE)
      (orientationDomain ε) (orientationFields (s, t))) := by
  refine mem_evolve_map orientationFields ?_ ?_ h
  · intro traj I hI
    refine ⟨fun t ht => ?_, hI.2⟩
    have h := hI.1 t ht
    exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.snd.snd.fst.prodMk
      (h.snd.snd.fst.prodMk (h.snd.snd.snd.fst.prodMk h.snd.snd.snd.snd.snd))))
  · rintro ⟨⟨pos, dir, speed, ω, posObs, β⟩, t⟩ hd
    exact hd

/-- The orientation scene that follows `motionTraj` from `s`; the angular progress grows by the
angle turned. -/
def orientationTraj (a r : ℝ) (v : Vec2) (s : OrientationScene) (t : ℝ) : OrientationScene :=
  let m := motionTraj a r v s.pos s.dir s.posObs s.speed s.ω t
  ⟨m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2, s.β + turnAngle s.ω (a / r) t⟩

/-- `orientationTraj` is a flow of the orientation plant for as long as the speed stays
nonnegative. -/
theorem orientationTraj_evolution {Vobs : ℝ} (k : Disturbance Vobs 1) (c : OrientationCommand)
    (s : OrientationScene) (T : ℝ) (hdom : ∀ t ∈ Set.Icc 0 T, 0 ≤ s.speed + k.δa * c.a * t) :
    IsEvolution (orientationTraj (k.δa * c.a) c.r k.vObs s)
      (Evolvable.denotation ((orientationPlant Vobs).dynamics k c))
      ((orientationPlant Vobs).domain k) s T := by
  refine ⟨?_, fun t ht => hdom t ht, fun t _ => ?_⟩
  · simp [orientationTraj, motionTraj_zero, turnAngle]
  · have h := hasDerivAt_motionTraj (k.δa * c.a) c.r k.vObs s.pos s.dir s.posObs s.speed s.ω t
    have hβ := (hasDerivAt_turnAngle s.ω (k.δa * c.a / c.r) t).const_add s.β
    refine HasDerivAt.hasDerivWithinAt ?_
    exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk (h.snd.snd.snd.fst.prodMk
      (h.snd.snd.snd.snd.prodMk hβ))))

/-- A decision of Model 6 brakes, keeps a stopped robot stopped, or takes a new curve that passed
its tests. -/
theorem mem_orientationController {A b Vobs Ω γ : ℝ} {ε : PosReal} {c c' : OrientationCommand}
    {s : OrientationScene} (hc : c' ∈ SetM.run (orientationController A b Vobs Ω γ ε c s)) :
    c' = { a := -b, ω := s.ω, r := c.r, posObs := s.posObs, β := s.β, visible := c.visible } ∨
      (s.speed = 0 ∧
        c' = { a := 0, ω := 0, r := c.r, posObs := s.posObs, β := s.β, visible := c.visible }) ∨
      (c'.a = A ∧ c'.β = 0 ∧ (-Ω ≤ c'.ω ∧ c'.ω ≤ Ω) ∧ (c'.r ≠ 0 ∧ c'.r * c'.ω = s.speed) ∧
        (c'.visible = true → stoppingMargin A b Vobs ε s.speed < infNorm (s.pos - c'.posObs)) ∧
        stoppingMargin A b 0 ε s.speed < γ * |c'.r|) := by
  obtain ⟨pos, dir, speed, ω, posObs, β⟩ := s
  simp only [orientationController, mem_run_orElse, mem_run_bind, mem_run_pure, mem_run_ite,
    mem_run_abort, mem_run_chooseFrom, mem_run_choose] at hc
  rcases hc with rfl | (⟨hs, rfl⟩ | ⟨-, -, hF, -⟩) | ⟨vis, -, ω', hω, r, hr, o, -,
    ⟨hvis, ⟨htest, ⟨hturn, rfl⟩ | ⟨-, -, hF, -⟩⟩ | ⟨-, -, hF, -⟩⟩ |
    ⟨hvis, ⟨hturn, rfl⟩ | ⟨-, -, hF, -⟩⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨hs, rfl⟩)
  · exact hF.elim
  · exact Or.inr (Or.inr ⟨rfl, rfl, hω, hr, fun _ => htest, hturn⟩)
  · exact hF.elim
  · exact hF.elim
  · exact Or.inr (Or.inr ⟨rfl, rfl, hω, hr, fun h => absurd h hvis, hturn⟩)
  · exact hF.elim

/-- The archive's orientation invariant on a scene, for the curve of the command, with the curve
relation of a moving robot. -/
def OrientationSceneInv (b V γ : ℝ) (c : OrientationCommand) : OrientationScene → Prop
  | { pos, dir, speed, ω, posObs, β } =>
    OrientationInv b V γ pos dir posObs speed c.r β c.visible ∧ (0 < speed → ω * c.r = speed)

theorem passiveOrientationSafety_safety (A b Vobs Ω γ : ℝ) (ε : PosReal)
    (hB : Bounds A b Vobs ε) :
    (passiveOrientationSafety A b Vobs Ω γ ε).Safety
      (fun _ c s => OrientationSceneInv b Vobs γ c s) where
  environment _ _ _ h _ _ := h
  controller k c s t hs c' hc' := by
    obtain ⟨hA, hb, hV, hε⟩ := hB
    obtain ⟨pos, dir, speed, ω, posObs, β⟩ := s
    obtain ⟨⟨hs0, hd, hr, hinv⟩, hcurve⟩ := hs
    change c' ∈ SetM.run (orientationController A b Vobs Ω γ ε c
      ⟨pos, dir, speed, ω, posObs, β⟩) at hc'
    have hready : OrientationReady A b Vobs ε γ pos dir c'.posObs speed (k.δa * c'.a) c'.r c'.β
        c'.visible ∧ (0 < k.δa * c'.a ∨ 0 < speed → c'.ω * c'.r = speed) := by
      rw [k.δa_eq_one, one_mul]
      rcases mem_orientationController hc' with rfl | ⟨h0, rfl⟩ |
        ⟨ha, hβ, -, ⟨hr', hω⟩, hvis, hturn⟩
      · refine ⟨Or.inl ⟨rfl, hs0, hd, hr, hinv⟩, fun h => ?_⟩
        rcases h with h | h
        · exact absurd h (by simp only; linarith)
        · exact hcurve h
      · refine ⟨Or.inr (Or.inl ⟨h0, rfl, hd, hr⟩), fun h => ?_⟩
        dsimp only at h0 ⊢
        rcases h with h | h <;> simp_all
      · refine ⟨Or.inr (Or.inr ⟨ha, hs0, hd, hr', hβ, hvis, hturn⟩), fun _ => ?_⟩
        rw [mul_comm]
        exact hω
    rintro ⟨s₀, t₀⟩ ⟨rfl, rfl⟩ ⟨⟨pr, dr, sr, ωr, or_, βr⟩, t'⟩ hs'
    exact orientation_step A b Vobs ε γ (k.δa * c'.a) c'.r c'.visible hA hb hV k.vObs pos dir
      c'.posObs speed c'.ω c'.β k.velocity_sq hready.2 hready.1 _ (orientation_flow ε k c' hs')

theorem orientationController_brake {A b Vobs Ω γ : ℝ} {ε : PosReal} {c : OrientationCommand}
    {s : OrientationScene} :
    { a := -b, ω := s.ω, r := c.r, posObs := s.posObs, β := s.β, visible := c.visible } ∈
      SetM.run (orientationController A b Vobs Ω γ ε c s) := by
  obtain ⟨⟩ := s
  simp [orientationController]

theorem orientationController_stay {A b Vobs Ω γ : ℝ} {ε : PosReal} {c : OrientationCommand}
    {s : OrientationScene} (h0 : s.speed = 0) :
    { a := 0, ω := 0, r := c.r, posObs := s.posObs, β := s.β, visible := c.visible } ∈
      SetM.run (orientationController A b Vobs Ω γ ε c s) := by
  obtain ⟨pos, dir, speed, ω, posObs, β⟩ := s
  dsimp only at h0
  subst h0
  simp [orientationController]

/-- On Model 6 some run gains a period wherever the plant is defined, as in `robot_gain`: a
stopped robot waits a period, a moving one brakes for a period or until it stops. -/
theorem orientation_gain (A b Vobs Ω γ : ℝ) (ε : PosReal) (hb : 0 < b) (hV : 0 ≤ Vobs) :
    ∀ x : Config (Disturbance Vobs 1) OrientationCommand OrientationScene,
      (orientationPlant Vobs).domain x.context x.state →
        ∃ y ∈ SetM.run ((passiveOrientationSafety A b Vobs Ω γ ε).program x),
          x.time + (passiveOrientationSafety A b Vobs Ω γ ε).period ≤ y.time := by
  refine (passiveOrientationSafety A b Vobs Ω γ ε).gain_of_rank
    (fun x => if x.state.speed = 0 then 0 else 1) ?_
  rintro ⟨k₀, c₀, s, t₀⟩ hx
  change 0 ≤ s.speed at hx
  have hk : calm hV le_rfl ∈
      SetM.run ((passiveOrientationSafety A b Vobs Ω γ ε).environment k₀ s) := mem_choose
  have hε : (0 : ℝ) < ε := ε.2
  by_cases h0 : s.speed = 0
  · have hc := orientationController_stay (A := A) (b := b) (Vobs := Vobs) (Ω := Ω) (γ := γ)
      (ε := ε) (c := c₀) h0
    have hEvol := orientationTraj_evolution (calm hV le_rfl)
      { a := 0, ω := 0, r := c₀.r, posObs := s.posObs, β := s.β, visible := c₀.visible }
      ⟨s.pos, s.dir, s.speed, 0, s.posObs, s.β⟩ ε (fun t _ => by simp [h0])
    exact ⟨_, (passiveOrientationSafety A b Vobs Ω γ ε).mem_step_of_evolution _ hk hc hε.le
      le_rfl hEvol, Or.inl le_rfl⟩
  · have hpos : 0 < s.speed := lt_of_le_of_ne hx (Ne.symm h0)
    have hc := orientationController_brake (A := A) (b := b) (Vobs := Vobs) (Ω := Ω) (γ := γ)
      (ε := ε) (c := c₀) (s := s)
    set c : OrientationCommand :=
      { a := -b, ω := s.ω, r := c₀.r, posObs := s.posObs, β := s.β, visible := c₀.visible }
    have hδ : (calm (Δa := 1) hV le_rfl).δa = 1 := rfl
    by_cases hlong : (ε : ℝ) ≤ s.speed / b
    · have hEvol := orientationTraj_evolution (calm hV le_rfl) c
        ⟨s.pos, s.dir, s.speed, s.ω, s.posObs, s.β⟩ ε (fun t ht => by
          have h := (le_div_iff₀ hb).mp (ht.2.trans hlong)
          simp only [c, hδ]
          nlinarith)
      exact ⟨_, (passiveOrientationSafety A b Vobs Ω γ ε).mem_step_of_evolution _ hk hc hε.le
        le_rfl hEvol, Or.inl le_rfl⟩
    · have hT : 0 ≤ s.speed / b := div_nonneg hx hb.le
      have hEvol := orientationTraj_evolution (calm hV le_rfl) c
        ⟨s.pos, s.dir, s.speed, s.ω, s.posObs, s.β⟩ (s.speed / b) (fun t ht => by
          have h := (le_div_iff₀ hb).mp ht.2
          simp only [c, hδ]
          nlinarith)
      refine ⟨_, (passiveOrientationSafety A b Vobs Ω γ ε).mem_step_of_evolution _ hk hc hT
        (le_of_not_ge hlong) hEvol, Or.inr ?_⟩
      have hstop : (orientationTraj ((calm (Δa := 1) hV le_rfl).δa * c.a) c.r
          (calm (Δa := 1) hV le_rfl).vObs ⟨s.pos, s.dir, s.speed, s.ω, s.posObs, s.β⟩
          (s.speed / b)).speed = 0 := by
        change s.speed + _ * (s.speed / b) = 0
        simp only [c, hδ]
        field_simp
        ring
      simp [hstop, h0]

/-- A run of Model 6 goes on from every state of the domain. -/
theorem passiveOrientationSafety_timeLockFree (A b Vobs Ω γ : ℝ) (ε : PosReal) (hb : 0 < b)
    (hV : 0 ≤ Vobs) {x : Config (Disturbance Vobs 1) OrientationCommand OrientationScene}
    (hx : 0 ≤ x.state.speed) : (passiveOrientationSafety A b Vobs Ω γ ε).TimeLockFree x :=
  (passiveOrientationSafety A b Vobs Ω γ ε).timeLockFree_of_uniform ε.2
    (orientation_gain A b Vobs Ω γ ε hb hV) (fun _ _ _ _ => hx)

/-- A decision with a unit curve and a visible obstacle point. -/
def orientationCommand₀ : OrientationCommand :=
  { a := 0, ω := 0, r := 1, posObs := 0, β := 0, visible := true }

theorem orientation_initial_inv {b V γ : ℝ} {c : OrientationCommand} {s : OrientationScene}
    (h : OrientationInitial s) (hr : c.r ≠ 0) : OrientationSceneInv b V γ c s := by
  obtain ⟨pos, dir, speed, ω, posObs, β⟩ := s
  obtain ⟨rfl, -, hd, -⟩ := h
  exact ⟨⟨le_rfl, (unitDirection_iff dir).mp hd, hr, fun h => (lt_irrefl 0 h).elim⟩,
    fun h => (lt_irrefl 0 h).elim⟩

/-- Journal Theorem 4 / archive "Theorem 4: Passive orientation safety". -/
theorem passiveOrientationSafety_verified (A b Vobs Ω γ : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hγ : 0 < γ) :
    (passiveOrientationSafety A b Vobs Ω γ ε).Verified
      (pre := fun x => OrientationInitial x.state ∧ x.command.r ≠ 0)
      (post := fun x => OrientationSafe γ x.command.visible x.state) where
  safe x hx y hy := by
    have h := (passiveOrientationSafety_safety A b Vobs Ω γ ε hBounds).ensures x
      (orientation_initial_inv hx.1 hx.2) y hy
    obtain ⟨k, c, ⟨pos, dir, speed, ω, posObs, β⟩, t⟩ := y
    intro hpos
    rcases orientation_safe b Vobs γ hBounds.2.1 hBounds.2.2.1 pos dir posObs speed c.r β
      c.visible h.1 hpos with h | h
    · exact Or.inl ((norm_sub_pos_iff _ _).mpr h)
    · exact Or.inr h
  timeLockFree x hx y hy := passiveOrientationSafety_timeLockFree A b Vobs Ω γ ε hBounds.2.1
    hBounds.2.2.1 ((passiveOrientationSafety_safety A b Vobs Ω γ ε hBounds).ensures x
      (orientation_initial_inv hx.1 hx.2) y hy).1.1
  nontrivial := ⟨⟨calm hBounds.2.2.1 le_rfl, orientationCommand₀, ⟨e₀, e₀, 0, 0, 0, 0⟩, 0⟩,
    ⟨calm hBounds.2.2.1 le_rfl, orientationCommand₀, ⟨0, e₀, 1, 0, 0, 0⟩, 0⟩,
    ⟨⟨rfl, by simp [norm_e₀], norm_e₀, rfl⟩, one_ne_zero⟩,
    fun h => by simpa [orientationCommand₀] using h one_pos⟩

/-! ### Model 12: multiple tracked obstacles -/

/-- A loop keeps a property of its state that every iteration keeps. -/
theorem mem_forIn_list_invariant {α β : Type} (P : β → Prop) (xs : List α)
    {f : α → β → SetM (ForInStep β)} (hf : ∀ a b, P b → ∀ r ∈ SetM.run (f a b), P r.value) :
    ∀ b, P b → ∀ r ∈ SetM.run (ForIn.forIn xs b f), P r := by
  induction xs with
  | nil =>
    intro b hb r hr
    simp only [List.forIn_nil, mem_run_pure] at hr
    exact hr ▸ hb
  | cons a xs ih =>
    intro b hb r hr
    simp only [List.forIn_cons, mem_run_bind] at hr
    obtain ⟨step, hstep, hr⟩ := hr
    cases step with
    | done v =>
      simp only [mem_run_pure] at hr
      exact hr ▸ hf a b hb _ hstep
    | yield v => exact ih v (hf a b hb _ hstep) r hr

/-- The environment of Model 12 keeps the tracked obstacles' velocities within their bounds. -/
theorem ctrl_obstacles_bounded (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (vObs : Obstacle → Vec2) (h : VelocitiesBounded obsIds Vobs vObs) :
    ∀ v ∈ SetM.run (ctrl_obstacles obsIds Vobs vObs), VelocitiesBounded obsIds Vobs v := by
  intro v hv
  simp only [ctrl_obstacles, mem_run_bind, mem_run_choose, true_and, mem_run_pure] at hv
  obtain ⟨n, w, hw, rfl⟩ := hv
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hw
  refine mem_forIn_list_invariant (VelocitiesBounded obsIds Vobs) _ ?_ vObs h _ hw
  intro _ u hu r hr
  simp only [mem_run_bind, mem_run_chooseFrom, mem_run_pure] at hr
  obtain ⟨i, -, vi, hvi, rfl⟩ := hr
  intro j hj
  by_cases hji : j = i
  · subst hji
    simpa using hvi
  · simpa [Function.update_of_ne hji] using hu j hj

/-- The environment of Model 12 may leave the velocities as they are. -/
theorem ctrl_obstacles_self (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (vObs : Obstacle → Vec2) : vObs ∈ SetM.run (ctrl_obstacles obsIds Vobs vObs) := by
  simp only [ctrl_obstacles, mem_run_bind, mem_run_choose, true_and, mem_run_pure]
  exact ⟨0, vObs, mem_forIn_range_zero _, rfl⟩

/-- The fields of the robot and of obstacle `i`, in the order of `motionODE`. -/
def nobsFields (i : Obstacle) : (Robot × (Obstacle → Vec2)) × ℝ → (Vec2 × Vec2 × ℝ × ℝ × Vec2) × ℝ
  | (({ pos, dir, speed, ω }, posObs), t) => ((pos, dir, speed, ω, posObs i), t)

/-- A flow of Model 12 is, for every tracked obstacle, a flow of `motionODE`. -/
theorem nobs_flow {obsIds : Set Obstacle} (ε : PosReal) (vObs : Obstacle → Vec2)
    (c : NobsCommand) {i : Obstacle} (hi : i ∈ obsIds) {s s' : Robot × (Obstacle → Vec2)}
    {t t' : ℝ}
    (h : (s', t') ∈ SetM.run (evolve ((nobsPlant obsIds).dynamics vObs c, CPSLib.timeODE)
      (fun (s, t) => t ≤ (ε : ℝ) ∧ (nobsPlant obsIds).domain vObs s) (s, t))) :
    nobsFields i (s', t') ∈ SetM.run (evolve (motionODE c.a c.r (vObs i), timeODE)
      (domain ε) (nobsFields i (s, t))) := by
  refine mem_evolve_map (nobsFields i) ?_ ?_ h
  · intro traj I hI
    refine ⟨fun t ht => ?_, hI.2⟩
    have h := hI.1.1 t ht
    exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk
      (h.snd.snd.snd.prodMk (hI.1.2 t ht i hi))))
  · rintro ⟨⟨⟨pos, dir, speed, ω⟩, posObs⟩, t⟩ hd
    exact hd

/-- A decision of Model 12 brakes, keeps a stopped robot stopped, or takes a new curve whose
clearance fits for every tracked obstacle. -/
theorem mem_nobsController {A b Ω : ℝ} {ε : PosReal} {obsIds : Set Obstacle}
    {Vobs : Obstacle → ℝ} {c c' : NobsCommand} {robot : Robot} {posObs : Obstacle → Vec2}
    (hc : c' ∈ SetM.run (nobsController A b Ω ε obsIds Vobs c (robot, posObs))) :
    c' = { a := -b, ω := robot.ω, r := c.r } ∨
      (robot.speed = 0 ∧ c' = { a := 0, ω := 0, r := c.r }) ∨
      ((-b ≤ c'.a ∧ c'.a ≤ A) ∧ (-Ω ≤ c'.ω ∧ c'.ω ≤ Ω) ∧
        (c'.r ≠ 0 ∧ c'.r * c'.ω = robot.speed) ∧
        ∀ i ∈ obsIds,
          actualMargin b (Vobs i) ε robot.speed c'.a < infNorm (robot.pos - posObs i)) := by
  obtain ⟨pos, dir, speed, ω⟩ := robot
  simp only [nobsController, mem_run_orElse, mem_run_bind, mem_run_pure, mem_run_ite,
    mem_run_abort, mem_run_chooseFrom, mem_run_ensure] at hc
  rcases hc with rfl | (⟨hs, rfl⟩ | ⟨-, -, hF, -⟩) | ⟨a, ha, ω', hω, r, hr, -, htest, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨hs, rfl⟩)
  · exact hF.elim
  · exact Or.inr (Or.inr ⟨ha, hω, hr, htest⟩)

/-- A velocity within its bound, in the archive's polynomial form. -/
theorem velocity_sq_of_norm {V : ℝ} {v : Vec2} (h : ‖v‖ ≤ V) : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 := by
  rw [← norm_sq_vec2]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- After a decision of Model 12, one tracked obstacle keeps the passive-safety invariant: the
robot brakes with the invariant, stays stopped, or takes a curve whose clearance fits. -/
theorem nobs_obstacle_clearance (b V ε a r : ℝ) (hb : 0 < b) (hV : 0 ≤ V) (hε : 0 < ε)
    (v p d o : Vec2) (s ω : ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2)
    (hready : (a = -b ∧ PassiveInv b V p d o s) ∨ (s = 0 ∧ a = 0 ∧ UnitDirectionSq d) ∨
      (-b ≤ a ∧ 0 ≤ s ∧ UnitDirectionSq d ∧ actualMargin b V ε s a < infNorm (p - o))) :
    ∀ res ∈ SetM.run (evolve (motionODE a r v, timeODE) (domain ε) ((p, d, s, ω, o), 0)),
      let ((pr, dr, sr, _ω, or_), _t) := res
      PassiveInv b V pr dr or_ sr := by
  rcases hready with ⟨rfl, hs0, hd, hclear⟩ | ⟨rfl, rfl, hd⟩ | ⟨ha, hs0, hd, hsafe⟩
  · by_cases hpos : 0 < s
    · exact passive_response_clearance (-b) b V ε (-b) r hb hV (.inl rfl) le_rfl v p d o s ω hv
        hd (by simpa [ClearanceGuard, stoppingMargin, hb.ne'] using hclear hpos)
    · rintro ⟨⟨pr, dr, sr, ωr, or_⟩, t⟩ hrun
      exact stopped_passive b V ε (-b) r v (by linarith) ((p, d, s, ω, o), 0)
        ⟨le_antisymm (le_of_not_gt hpos) hs0, hd⟩ _ hrun
  · rintro ⟨⟨pr, dr, sr, ωr, or_⟩, t⟩ hrun
    exact stopped_passive b V ε 0 r v le_rfl ((p, d, 0, ω, o), 0) ⟨rfl, hd⟩ _ hrun
  · exact actual_clearance b V ε a r hb hV hε ha v p d o s ω hs0 hv hd hsafe

/-- The archive's passive-safety invariant for every tracked obstacle. -/
def NobsSceneInv (b : ℝ) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ) :
    Robot × (Obstacle → Vec2) → Prop
  | ({ pos, dir, speed, .. }, posObs) =>
    ∀ i ∈ obsIds, PassiveInv b (Vobs i) pos dir (posObs i) speed

theorem multipleObstacles_safety (A b Ω : ℝ) (ε : PosReal) (obsIds : Set Obstacle)
    (Vobs : Obstacle → ℝ) (hb : 0 < b) (hVobs : ∀ i ∈ obsIds, 0 ≤ Vobs i) :
    (multipleObstacles A b Ω ε obsIds Vobs).Safety
      (fun vObs _ s => VelocitiesBounded obsIds Vobs vObs ∧ NobsSceneInv b obsIds Vobs s) where
  environment vObs _ _ h _ hv := ⟨ctrl_obstacles_bounded obsIds Vobs vObs h.1 _ hv, h.2⟩
  controller vObs c s t hs c' hc' := by
    obtain ⟨⟨pos, dir, speed, ω⟩, posObs⟩ := s
    obtain ⟨hv, hinv⟩ := hs
    change c' ∈ SetM.run (nobsController A b Ω ε obsIds Vobs c (⟨pos, dir, speed, ω⟩, posObs))
      at hc'
    have hready : ∀ i ∈ obsIds, (c'.a = -b ∧ PassiveInv b (Vobs i) pos dir (posObs i) speed) ∨
        (speed = 0 ∧ c'.a = 0 ∧ UnitDirectionSq dir) ∨ (-b ≤ c'.a ∧ 0 ≤ speed ∧
          UnitDirectionSq dir ∧
          actualMargin b (Vobs i) ε speed c'.a < infNorm (pos - posObs i)) := by
      intro i hi
      obtain ⟨hs0, hd, -⟩ := hinv i hi
      rcases mem_nobsController hc' with rfl | ⟨h0, rfl⟩ | ⟨⟨ha, -⟩, -, -, htest⟩
      · exact Or.inl ⟨rfl, hinv i hi⟩
      · exact Or.inr (Or.inl ⟨h0, rfl, hd⟩)
      · exact Or.inr (Or.inr ⟨ha, hs0, hd, htest i hi⟩)
    rintro ⟨s₀, t₀⟩ ⟨rfl, rfl⟩ ⟨⟨⟨pr, dr, sr, ωr⟩, or_⟩, t'⟩ hs'
    refine ⟨hv, fun i hi => ?_⟩
    have hf := nobs_flow ε vObs c' hi hs'
    change ((pr, dr, sr, ωr, or_ i), t') ∈ SetM.run (evolve (motionODE c'.a c'.r (vObs i), timeODE)
      (domain ε) ((pos, dir, speed, c'.ω, posObs i), 0)) at hf
    exact nobs_obstacle_clearance b (Vobs i) ε c'.a c'.r hb (hVobs i hi) ε.2 (vObs i) pos dir
      (posObs i) speed c'.ω (velocity_sq_of_norm (hv i hi)) (hready i hi) _ hf

/-- The robot follows `motionTraj` and every obstacle moves with its velocity. -/
def nobsTraj (a r : ℝ) (vObs : Obstacle → Vec2) (robot : Robot) (posObs : Obstacle → Vec2)
    (t : ℝ) : Robot × (Obstacle → Vec2) :=
  let m := motionTraj a r 0 robot.pos robot.dir 0 robot.speed robot.ω t
  (⟨m.1, m.2.1, m.2.2.1, m.2.2.2.1⟩, fun i => posObs i + t • vObs i)

/-- `nobsTraj` is a flow of Model 12's plant for as long as the speed stays nonnegative. -/
theorem nobsTraj_evolution {obsIds : Set Obstacle} (vObs : Obstacle → Vec2) (c : NobsCommand)
    (robot : Robot) (posObs : Obstacle → Vec2) (T : ℝ)
    (hdom : ∀ t ∈ Set.Icc 0 T, 0 ≤ robot.speed + c.a * t) :
    IsEvolution (nobsTraj c.a c.r vObs robot posObs)
      (Evolvable.denotation ((nobsPlant obsIds).dynamics vObs c))
      ((nobsPlant obsIds).domain vObs) (robot, posObs) T := by
  refine ⟨?_, fun t ht => hdom t ht, fun t _ => ?_, fun t _ i _ => ?_⟩
  · simp [nobsTraj, motionTraj_zero]
  · have h := hasDerivAt_motionTraj c.a c.r 0 robot.pos robot.dir 0 robot.speed robot.ω t
    refine HasDerivAt.hasDerivWithinAt ?_
    exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk h.snd.snd.snd.fst))
  · have h := ((hasDerivAt_id t).smul_const (vObs i)).const_add (posObs i)
    rw [one_smul] at h
    exact h.hasDerivWithinAt

/-- On Model 12 some run gains a period wherever the plant is defined, as in `robot_gain`. -/
theorem nobs_gain (A b Ω : ℝ) (ε : PosReal) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (hb : 0 < b) :
    ∀ x : Config (Obstacle → Vec2) NobsCommand (Robot × (Obstacle → Vec2)),
      (nobsPlant obsIds).domain x.context x.state →
        ∃ y ∈ SetM.run ((multipleObstacles A b Ω ε obsIds Vobs).program x),
          x.time + (multipleObstacles A b Ω ε obsIds Vobs).period ≤ y.time := by
  refine (multipleObstacles A b Ω ε obsIds Vobs).gain_of_rank
    (fun x => if x.state.1.speed = 0 then 0 else 1) ?_
  rintro ⟨vObs, c₀, ⟨robot, posObs⟩, t₀⟩ hx
  change 0 ≤ robot.speed at hx
  have hk : vObs ∈ SetM.run ((multipleObstacles A b Ω ε obsIds Vobs).environment vObs
      (robot, posObs)) := ctrl_obstacles_self obsIds Vobs vObs
  have hε : (0 : ℝ) < ε := ε.2
  have hctrl : ∀ c', c' ∈ SetM.run (nobsController A b Ω ε obsIds Vobs c₀ (robot, posObs)) →
      c' ∈ SetM.run ((multipleObstacles A b Ω ε obsIds Vobs).controller vObs c₀ (robot, posObs)
        t₀) := fun _ h => h
  by_cases h0 : robot.speed = 0
  · have hc : { a := 0, ω := 0, r := c₀.r } ∈ SetM.run
        ((multipleObstacles A b Ω ε obsIds Vobs).controller vObs c₀ (robot, posObs) t₀) := by
      apply hctrl
      obtain ⟨pos, dir, speed, ω⟩ := robot
      dsimp only at h0
      subst h0
      simp [nobsController]
    have hEvol := nobsTraj_evolution (obsIds := obsIds) vObs { a := 0, ω := 0, r := c₀.r }
      { robot with ω := 0 } posObs ε (fun t _ => by simp [h0])
    exact ⟨_, (multipleObstacles A b Ω ε obsIds Vobs).mem_step_of_evolution
      ⟨vObs, c₀, (robot, posObs), t₀⟩ hk hc hε.le le_rfl hEvol, Or.inl le_rfl⟩
  · have hpos : 0 < robot.speed := lt_of_le_of_ne hx (Ne.symm h0)
    have hc : { a := -b, ω := robot.ω, r := c₀.r } ∈ SetM.run
        ((multipleObstacles A b Ω ε obsIds Vobs).controller vObs c₀ (robot, posObs) t₀) := by
      apply hctrl
      obtain ⟨⟩ := robot
      simp [nobsController]
    set c : NobsCommand := { a := -b, ω := robot.ω, r := c₀.r }
    by_cases hlong : (ε : ℝ) ≤ robot.speed / b
    · have hEvol := nobsTraj_evolution (obsIds := obsIds) vObs c { robot with ω := robot.ω }
        posObs ε (fun t ht => by
          have h := (le_div_iff₀ hb).mp (ht.2.trans hlong)
          simp only [c]
          nlinarith)
      exact ⟨_, (multipleObstacles A b Ω ε obsIds Vobs).mem_step_of_evolution
        ⟨vObs, c₀, (robot, posObs), t₀⟩ hk hc hε.le le_rfl hEvol, Or.inl le_rfl⟩
    · have hT : 0 ≤ robot.speed / b := div_nonneg hx hb.le
      have hEvol := nobsTraj_evolution (obsIds := obsIds) vObs c { robot with ω := robot.ω }
        posObs (robot.speed / b) (fun t ht => by
          have h := (le_div_iff₀ hb).mp ht.2
          simp only [c]
          nlinarith)
      refine ⟨_, (multipleObstacles A b Ω ε obsIds Vobs).mem_step_of_evolution
        ⟨vObs, c₀, (robot, posObs), t₀⟩ hk hc hT (le_of_not_ge hlong) hEvol, Or.inr ?_⟩
      have hstop : (nobsTraj c.a c.r vObs { robot with ω := robot.ω } posObs
          (robot.speed / b)).1.speed = 0 := by
        change robot.speed + _ * (robot.speed / b) = 0
        simp only [c]
        field_simp
        ring
      simp [hstop, h0]

/-- A run of Model 12 goes on from every state of the domain. -/
theorem multipleObstacles_timeLockFree (A b Ω : ℝ) (ε : PosReal) (obsIds : Set Obstacle)
    (Vobs : Obstacle → ℝ) (hb : 0 < b)
    {x : Config (Obstacle → Vec2) NobsCommand (Robot × (Obstacle → Vec2))}
    (hx : (nobsPlant obsIds).domain x.context x.state) :
    (multipleObstacles A b Ω ε obsIds Vobs).TimeLockFree x := by
  obtain ⟨vObs, c, ⟨robot, posObs⟩, t⟩ := x
  exact (multipleObstacles A b Ω ε obsIds Vobs).timeLockFree_of_uniform ε.2
    (nobs_gain A b Ω ε obsIds Vobs hb) (fun _ _ _ _ => hx)

theorem nobs_initial_inv {b : ℝ} {obsIds : Set Obstacle} {Vobs : Obstacle → ℝ}
    {s : Robot × (Obstacle → Vec2)} (h : NobsInitial s) : NobsSceneInv b obsIds Vobs s := by
  obtain ⟨⟨pos, dir, speed, ω⟩, posObs⟩ := s
  obtain ⟨rfl, hd⟩ := h
  exact fun _ _ => ⟨le_rfl, (unitDirection_iff dir).mp hd, fun h => (lt_irrefl 0 h).elim⟩

/-- Journal Theorem 10, with initial bounds on the tracked obstacles' velocities, for a nonempty
set of tracked obstacles. -/
theorem multipleObstacles_verified (A b Ω : ℝ) (ε : PosReal) (obsIds : Set Obstacle)
    (Vobs : Obstacle → ℝ) (hBounds : 0 ≤ A ∧ 0 < b ∧ 0 ≤ Ω) (hVobs : ∀ i ∈ obsIds, 0 ≤ Vobs i)
    (hTracked : obsIds.Nonempty) :
    (multipleObstacles A b Ω ε obsIds Vobs).Verified
      (pre := fun x =>
        NobsInitial x.state ∧ x.command.r ≠ 0 ∧ VelocitiesBounded obsIds Vobs x.context)
      (post := fun x => NobsSafe obsIds x.state) where
  safe x hx y hy := by
    have h := ((multipleObstacles_safety A b Ω ε obsIds Vobs hBounds.2.1 hVobs).ensures x
      ⟨hx.2.2, nobs_initial_inv hx.1⟩ y hy).2
    obtain ⟨k, c, ⟨⟨pos, dir, speed, ω⟩, posObs⟩, t⟩ := y
    intro hspeed i hi
    obtain ⟨hs0, -, hclear⟩ := h i hi
    have hpos : 0 < speed := lt_of_le_of_ne hs0 (Ne.symm hspeed)
    have hstop : 0 ≤ stopDist b speed := div_nonneg (sq_nonneg _) (by linarith [hBounds.2.1])
    have hmove := div_nonneg (mul_nonneg (hVobs i hi) hs0) hBounds.2.1.le
    linarith [hclear hpos]
  timeLockFree x hx y hy := by
    have h := ((multipleObstacles_safety A b Ω ε obsIds Vobs hBounds.2.1 hVobs).ensures x
      ⟨hx.2.2, nobs_initial_inv hx.1⟩ y hy).2
    obtain ⟨i, hi⟩ := hTracked
    obtain ⟨k, c, ⟨⟨pos, dir, speed, ω⟩, posObs⟩, t⟩ := y
    exact multipleObstacles_timeLockFree A b Ω ε obsIds Vobs hBounds.2.1 (h i hi).1
  nontrivial := by
    obtain ⟨i, hi⟩ := hTracked
    refine ⟨⟨fun _ => 0, ⟨0, 0, 1⟩, (⟨0, e₀, 0, 0⟩, fun _ => 0), 0⟩,
      ⟨fun _ => 0, ⟨0, 0, 1⟩, (⟨0, e₀, 1, 0⟩, fun _ => 0), 0⟩,
      ⟨⟨rfl, norm_e₀⟩, one_ne_zero, fun j hj => by simpa using hVobs j hj⟩, fun h => ?_⟩
    have := h one_ne_zero i hi
    simp [infNorm] at this

/-! ### Model 13: waypoint navigation -/

/-- The fields of a line state, in the order of `lineMotion`. -/
def lineFields : Line × ℝ → (ℝ × ℝ) × ℝ
  | ({ pos, speed }, t) => ((pos, speed), t)

/-- A flow of the line plant is a flow of `lineMotion`. -/
theorem line_flow (ε : PosReal) (a : ℝ) {s s' : Line} {t t' : ℝ}
    (h : (s', t') ∈ SetM.run (evolve (linePlant.dynamics () a, CPSLib.timeODE)
      (fun (s, t) => t ≤ (ε : ℝ) ∧ linePlant.domain () s) (s, t))) :
    lineFields (s', t') ∈ SetM.run (evolve (lineMotion a, timeODE) (lineDomain ε)
      (lineFields (s, t))) := by
  refine mem_evolve_map lineFields ?_ ?_ h
  · intro traj I hI
    exact ⟨fun t ht => hI.1 t ht, hI.2⟩
  · rintro ⟨⟨pos, speed⟩, t⟩ hd
    exact hd

theorem hasDerivAt_quad (p s a t : ℝ) :
    HasDerivAt (fun τ : ℝ => p + s * τ + a / 2 * τ ^ 2) (s + a * t) t := by
  convert ((hasDerivAt_const t p).add ((hasDerivAt_id t).const_mul s)).add
    (((hasDerivAt_id t).pow 2).const_mul (a / 2)) using 1
  · rfl
  · dsimp
    ring

theorem hasDerivAt_lin (s a t : ℝ) : HasDerivAt (fun τ : ℝ => s + a * τ) a t := by
  have h := ((hasDerivAt_id t).const_mul a).const_add s
  rwa [mul_one] at h

/-- Motion on the line with constant acceleration `a` from `s`. -/
def lineTraj (a : ℝ) (s : Line) (t : ℝ) : Line :=
  ⟨s.pos + s.speed * t + a / 2 * t ^ 2, s.speed + a * t⟩

/-- `lineTraj` is a flow of the line plant for as long as the speed stays nonnegative. -/
theorem lineTraj_evolution (a : ℝ) (s : Line) (T : ℝ)
    (hdom : ∀ t ∈ Set.Icc 0 T, 0 ≤ s.speed + a * t) :
    IsEvolution (lineTraj a s) (Evolvable.denotation (linePlant.dynamics () a))
      (linePlant.domain ()) s T := by
  refine ⟨?_, fun t ht => hdom t ht, fun t _ => ?_⟩
  · simp [lineTraj]
  · exact ((hasDerivAt_quad s.pos s.speed a t).prodMk
      (hasDerivAt_lin s.speed a t)).hasDerivWithinAt

/-- A decision of Model 13 brakes, keeps a stopped robot stopped, accelerates fully with room
and below the speed limit, or approaches with a bounded acceleration. -/
theorem mem_waypointController {A b g Δg Vg : ℝ} {ε : PosReal} {s : Line} {a : ℝ}
    (h : a ∈ SetM.run (waypointController A b g Δg Vg ε s)) :
    a = -b ∨ (s.speed = 0 ∧ a = 0) ∨
      (s.pos + stoppingMargin A b 0 ε s.speed < g + Δg ∧ s.speed + A * ε ≤ Vg ∧ a = A) ∨
      (s.pos ≤ g - Δg ∧ s.speed ≤ Vg ∧ -b ≤ a ∧ a ≤ (Vg - s.speed) / ε ∧ a ≤ A) := by
  obtain ⟨pos, speed⟩ := s
  simp only [waypointController, mem_run_orElse, mem_run_bind, mem_run_pure, mem_run_ite,
    mem_run_abort, mem_run_chooseFrom] at h
  rcases h with rfl | (⟨hs, rfl⟩ | ⟨-, -, hF, -⟩) | (⟨⟨h1, h2⟩, rfl⟩ | ⟨-, -, hF, -⟩) |
    (⟨⟨hp, hs⟩, ha⟩ | ⟨-, -, hF, -⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨hs, rfl⟩)
  · exact hF.elim
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩))
  · exact hF.elim
  · exact Or.inr (Or.inr (Or.inr ⟨hp, hs, ha⟩))
  · exact hF.elim

theorem waypointController_brake {A b g Δg Vg : ℝ} {ε : PosReal} {s : Line} :
    -b ∈ SetM.run (waypointController A b g Δg Vg ε s) := by
  obtain ⟨⟩ := s
  simp [waypointController]

theorem waypointController_stay {A b g Δg Vg : ℝ} {ε : PosReal} {s : Line} (h0 : s.speed = 0) :
    0 ∈ SetM.run (waypointController A b g Δg Vg ε s) := by
  obtain ⟨pos, speed⟩ := s
  dsimp only at h0
  subst h0
  simp [waypointController]

/-- The archive's waypoint invariant on a line state. -/
def WaypointSceneInv (b g Δg Vg : ℝ) : Line → Prop
  | { pos, speed } => WaypointInv b g Δg Vg pos speed

theorem waypoint_safety (A b g Δg Vg : ℝ) (ε : PosReal) (hBounds : WaypointBounds A b ε Δg Vg) :
    (waypoint A b g Δg Vg ε).Safety (fun _ _ s => WaypointSceneInv b g Δg Vg s) where
  controller k c s t hs a ha := by
    obtain ⟨pos, speed⟩ := s
    change a ∈ SetM.run (waypointController A b g Δg Vg ε ⟨pos, speed⟩) at ha
    have hready : WaypointReady A b ε g Δg Vg pos speed a := by
      rcases mem_waypointController ha with rfl | ⟨h0, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨hp, hsV, -, haV, -⟩
      · exact Or.inl ⟨rfl, hs⟩
      · exact Or.inr (Or.inl ⟨h0, rfl, hs⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hs.1, h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hp, hs.1, hsV, haV⟩))
    rintro ⟨s₀, t₀⟩ ⟨rfl, rfl⟩ ⟨⟨pr, sr⟩, t'⟩ hs'
    exact waypoint_phase A b ε g Δg Vg pos speed a hBounds hready _ (line_flow ε a hs')

/-- A cycle of Model 13 with the decision `a`, along `lineTraj` for `T`. -/
theorem waypoint_step_mem (A b g Δg Vg : ℝ) (ε : PosReal) (x : Config Unit ℝ Line) (a : ℝ)
    (ha : a ∈ SetM.run (waypointController A b g Δg Vg ε x.state)) (T : ℝ) (hT : 0 ≤ T)
    (hTε : T ≤ ε) (hdom : ∀ t ∈ Set.Icc 0 T, 0 ≤ x.state.speed + a * t) :
    ⟨x.context, a, lineTraj a x.state T, x.time + T⟩ ∈
      SetM.run ((waypoint A b g Δg Vg ε).step x) :=
  (waypoint A b g Δg Vg ε).mem_step_of_evolution x
    ((waypoint A b g Δg Vg ε).environment_stays x.context x.state) ha hT hTε
    (lineTraj_evolution a x.state T hdom)

/-- On Model 13 some run gains a period wherever the plant is defined: a stopped robot waits a
period, a moving one brakes for a period or until it stops. -/
theorem waypoint_gain (A b g Δg Vg : ℝ) (ε : PosReal) (hb : 0 < b) :
    ∀ x : Config Unit ℝ Line, linePlant.domain x.context x.state →
      ∃ y ∈ SetM.run ((waypoint A b g Δg Vg ε).program x),
        x.time + (waypoint A b g Δg Vg ε).period ≤ y.time := by
  refine (waypoint A b g Δg Vg ε).gain_of_rank (fun x => if x.state.speed = 0 then 0 else 1) ?_
  intro x hx
  change 0 ≤ x.state.speed at hx
  have hε : (0 : ℝ) < ε := ε.2
  by_cases h0 : x.state.speed = 0
  · exact ⟨_, waypoint_step_mem A b g Δg Vg ε x 0 (waypointController_stay h0) ε hε.le le_rfl
      (fun t _ => by simp [h0]), Or.inl le_rfl⟩
  · by_cases hlong : (ε : ℝ) ≤ x.state.speed / b
    · exact ⟨_, waypoint_step_mem A b g Δg Vg ε x (-b) waypointController_brake ε hε.le le_rfl
        (fun t ht => by
          have h := (le_div_iff₀ hb).mp (ht.2.trans hlong)
          nlinarith), Or.inl le_rfl⟩
    · have hT : 0 ≤ x.state.speed / b := div_nonneg hx hb.le
      refine ⟨_, waypoint_step_mem A b g Δg Vg ε x (-b) waypointController_brake
        (x.state.speed / b) hT (le_of_not_ge hlong) (fun t ht => by
          have h := (le_div_iff₀ hb).mp ht.2
          nlinarith), Or.inr ?_⟩
      have hstop : (lineTraj (-b) x.state (x.state.speed / b)).speed = 0 := by
        simp only [lineTraj]
        field_simp
        ring
      simp [hstop, h0]

theorem waypoint_initial_inv {A b g Δg Vg : ℝ} {ε : ℝ} (hBounds : WaypointBounds A b ε Δg Vg)
    {s : Line} (h : BeforeWaypoint g Δg s) : WaypointSceneInv b g Δg Vg s := by
  obtain ⟨hA, hb, hε, hVg, hΔg⟩ := hBounds
  have hV : 0 ≤ Vg := by nlinarith
  have hstopV : 0 ≤ stopDist b Vg := div_nonneg (sq_nonneg _) (by positivity)
  obtain ⟨pos, speed⟩ := s
  obtain ⟨rfl, hp⟩ := h
  have hΔ : 0 < Δg := by nlinarith
  exact ⟨le_rfl, hV, by norm_num [stopDist]; linarith⟩

/-- Journal Theorem 11 / archive "Theorem 11: Reach waypoint", safety: the robot stays before the
far boundary of the waypoint region. -/
theorem waypoint_verified (A b g Δg Vg : ℝ) (ε : PosReal) (hBounds : WaypointBounds A b ε Δg Vg) :
    (waypoint A b g Δg Vg ε).Verified
      (pre := fun x => BeforeWaypoint g Δg x.state)
      (post := fun x => BeforeFarBoundary g Δg x.state) where
  safe x hx y hy := by
    have h := (waypoint_safety A b g Δg Vg ε hBounds).ensures x (waypoint_initial_inv hBounds hx)
      y hy
    obtain ⟨k, c, ⟨pos, speed⟩, t⟩ := y
    obtain ⟨-, -, hclear⟩ := h
    have hstop : 0 ≤ stopDist b speed := div_nonneg (sq_nonneg _) (by linarith [hBounds.2.1])
    change pos < g + Δg
    linarith
  timeLockFree x hx y hy := (waypoint A b g Δg Vg ε).timeLockFree_of_uniform ε.2
    (waypoint_gain A b g Δg Vg ε hBounds.2.1) (fun _ _ _ _ => by
      have h := (waypoint_safety A b g Δg Vg ε hBounds).ensures x
        (waypoint_initial_inv hBounds hx) y hy
      obtain ⟨k, c, ⟨pos, speed⟩, t⟩ := y
      exact h.1)
  nontrivial := ⟨⟨(), 0, ⟨g - Δg - 1, 0⟩, 0⟩, ⟨(), 0, ⟨g + Δg, 0⟩, 0⟩,
    ⟨rfl, by linarith⟩, fun h => lt_irrefl _ h⟩

/-! ### Model 14: intersection navigation -/

/-- The fields of a crossing, in the order of `intersectionMotion`. -/
def crossingFields : Crossing × ℝ → (ℝ × ℝ × ℝ × ℝ) × ℝ
  | ({ pos, speed, posObs, vObs }, t) => ((pos, speed, posObs, vObs), t)

/-- A flow of the crossing plant is a flow of `intersectionMotion`. -/
theorem crossing_flow {A b Vmin : ℝ} (ε : PosReal) (k : ObstacleAccel A b) (a : ℝ)
    {s s' : Crossing} {t t' : ℝ}
    (h : (s', t') ∈ SetM.run (evolve ((crossingPlant A b Vmin).dynamics k a, CPSLib.timeODE)
      (fun (s, t) => t ≤ (ε : ℝ) ∧ (crossingPlant A b Vmin).domain k s) (s, t))) :
    crossingFields (s', t') ∈ SetM.run (evolve (intersectionMotion a k.aObs, timeODE)
      (intersectionDomain ε Vmin) (crossingFields (s, t))) := by
  refine mem_evolve_map crossingFields ?_ ?_ h
  · intro traj I hI
    exact ⟨fun t ht => hI.1 t ht, hI.2⟩
  · rintro ⟨⟨pos, speed, posObs, vObs⟩, t⟩ hd
    exact hd

/-- A decision of Model 14 is ready for the flow wherever the invariant holds. -/
theorem crossing_ready {A b Vmin : ℝ} {ε : PosReal} {s : Crossing} {a : ℝ}
    (hinv : IntersectionInv A b Vmin s.pos s.speed s.posObs s.vObs)
    (h : a ∈ SetM.run (crossingController A b Vmin ε s)) :
    IntersectionReady A b Vmin ε s.pos s.speed s.posObs s.vObs a := by
  obtain ⟨pos, speed, posObs, vObs⟩ := s
  simp only [crossingController, mem_run_orElse, mem_run_bind, mem_run_pure, mem_run_ite,
    mem_run_abort, mem_run_chooseFrom] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, ⟨h2, ha⟩ | ⟨h2, ⟨h3, rfl⟩ | ⟨h3, rfl | (⟨h0, rfl⟩ | ⟨-, -, hF, -⟩) |
    (⟨hm, rfl⟩ | ⟨-, -, hF, -⟩)⟩⟩⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨h2, ha⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, intersection_fallback A b Vmin ε pos speed posObs vObs hinv h1 h2 h3⟩)))
  · subst h0
    have h := intersection_fallback A b Vmin ε pos 0 posObs vObs hinv h1 h2 h3
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simpa [stopDist] using h⟩))))
  · exact hF.elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hm⟩))))
  · exact hF.elim

/-- The obstacle keeps its speed. -/
def still {A b : ℝ} (hA : 0 < A) (hb : 0 < b) : ObstacleAccel A b :=
  ⟨0, by linarith, hA.le⟩

/-- Both move with constant speed, the robot with acceleration `a`. -/
def crossingTraj (a : ℝ) (s : Crossing) (t : ℝ) : Crossing :=
  ⟨s.pos + s.speed * t + a / 2 * t ^ 2, s.speed + a * t, s.posObs + s.vObs * t, s.vObs⟩

/-- `crossingTraj` is a flow of the crossing plant while the obstacle keeps its speed, for as long
as the robot's speed stays nonnegative. -/
theorem crossingTraj_evolution {A b Vmin : ℝ} (hA : 0 < A) (hb : 0 < b) (a : ℝ) (s : Crossing)
    (T : ℝ) (hv : Vmin ≤ s.vObs) (hdom : ∀ t ∈ Set.Icc 0 T, 0 ≤ s.speed + a * t) :
    IsEvolution (crossingTraj a s)
      (Evolvable.denotation ((crossingPlant A b Vmin).dynamics (still hA hb) a))
      ((crossingPlant A b Vmin).domain (still hA hb)) s T := by
  refine ⟨?_, fun t ht => ⟨hdom t ht, hv⟩, fun t _ => ?_⟩
  · simp [crossingTraj]
  · exact ((hasDerivAt_quad s.pos s.speed a t).prodMk ((hasDerivAt_lin s.speed a t).prodMk
      ((hasDerivAt_lin s.posObs s.vObs t).prodMk (hasDerivAt_const t s.vObs)))).hasDerivWithinAt

/-- A cycle of Model 14 with the decision `a`, while the obstacle keeps its speed. -/
theorem intersection_step_mem {A b Vmin : ℝ} (ε : PosReal) (hA : 0 < A) (hb : 0 < b)
    (x : Config (ObstacleAccel A b) ℝ Crossing) (a : ℝ)
    (ha : a ∈ SetM.run (crossingController A b Vmin ε x.state)) (T : ℝ) (hT : 0 ≤ T)
    (hTε : T ≤ ε) (hv : Vmin ≤ x.state.vObs)
    (hdom : ∀ t ∈ Set.Icc 0 T, 0 ≤ x.state.speed + a * t) :
    ⟨still hA hb, a, crossingTraj a x.state T, x.time + T⟩ ∈
      SetM.run ((intersection A b Vmin ε hA hb).step x) :=
  (intersection A b Vmin ε hA hb).mem_step_of_evolution x mem_choose ha hT hTε
    (crossingTraj_evolution hA hb a x.state T hv hdom)

/-- The robot can always coast, or brake while it moves. -/
theorem crossingController_coast_or_brake {A b Vmin : ℝ} {ε : PosReal} {s : Crossing}
    (hA : 0 ≤ A) (hb : 0 ≤ b) :
    (0 : ℝ) ∈ SetM.run (crossingController A b Vmin ε s) ∨
      (s.speed ≠ 0 ∧ -b ∈ SetM.run (crossingController A b Vmin ε s)) := by
  obtain ⟨pos, speed, posObs, vObs⟩ := s
  dsimp only
  by_cases h1 : AfterX pos posObs
  · left
    simp [crossingController, h1, hA, hb]
  by_cases h2 : PassFaster A Vmin ε pos speed posObs vObs
  · left
    simp only [crossingController]
    rw [ite_eq_right h1, ite_eq_left h2]
    simp [hA]
  by_cases h3 : PassCoast Vmin pos speed posObs
  · left
    simp only [crossingController]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    simp
  by_cases h0 : speed = 0
  · left
    simp only [crossingController]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    simp [h0]
  · right
    refine ⟨h0, ?_⟩
    simp only [crossingController]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    simp

/-- The archive's intersection invariant on a crossing. -/
def CrossingSceneInv (A b Vmin : ℝ) : Crossing → Prop
  | { pos, speed, posObs, vObs } => IntersectionInv A b Vmin pos speed posObs vObs

theorem intersection_safety (A b Vmin : ℝ) (ε : PosReal) (hA : 0 < A) (hb : 0 < b)
    (hVmin : 0 < Vmin) :
    (intersection A b Vmin ε hA hb).Safety (fun _ _ s => CrossingSceneInv A b Vmin s) where
  environment _ _ _ h _ _ := h
  controller k c s t hs a ha := by
    obtain ⟨pos, speed, posObs, vObs⟩ := s
    change a ∈ SetM.run (crossingController A b Vmin ε ⟨pos, speed, posObs, vObs⟩) at ha
    have hready := crossing_ready (s := ⟨pos, speed, posObs, vObs⟩) hs ha
    rintro ⟨s₀, t₀⟩ ⟨rfl, rfl⟩ ⟨⟨pr, sr, or_, vr⟩, t'⟩ hs'
    exact intersection_phase A b Vmin ε pos speed posObs vObs a k.aObs hA hb hVmin ε.2 hs.1
      hs.2.1 k.aObs_mem.2 hready _ (crossing_flow ε k a hs')

/-- On Model 14 some run gains a period wherever the plant is defined: the robot coasts for a
period, or brakes for a period or until it stops. -/
theorem intersection_gain (A b Vmin : ℝ) (ε : PosReal) (hA : 0 < A) (hb : 0 < b) :
    ∀ x : Config (ObstacleAccel A b) ℝ Crossing,
      (crossingPlant A b Vmin).domain x.context x.state →
        ∃ y ∈ SetM.run ((intersection A b Vmin ε hA hb).program x),
          x.time + (intersection A b Vmin ε hA hb).period ≤ y.time := by
  refine (intersection A b Vmin ε hA hb).gain_of_rank
    (fun x => if x.state.speed = 0 then 0 else 1) ?_
  intro x hx
  obtain ⟨hs, hv⟩ : 0 ≤ x.state.speed ∧ Vmin ≤ x.state.vObs := hx
  have hε : (0 : ℝ) < ε := ε.2
  rcases crossingController_coast_or_brake (Vmin := Vmin) (ε := ε) (s := x.state) hA.le hb.le
    with hc | ⟨h0, hc⟩
  · exact ⟨_, intersection_step_mem ε hA hb x 0 hc ε hε.le le_rfl hv (fun t _ => by simpa using hs),
      Or.inl le_rfl⟩
  · by_cases hlong : (ε : ℝ) ≤ x.state.speed / b
    · exact ⟨_, intersection_step_mem ε hA hb x (-b) hc ε hε.le le_rfl hv (fun t ht => by
        have h := (le_div_iff₀ hb).mp (ht.2.trans hlong)
        nlinarith), Or.inl le_rfl⟩
    · have hT : 0 ≤ x.state.speed / b := div_nonneg hs hb.le
      refine ⟨_, intersection_step_mem ε hA hb x (-b) hc (x.state.speed / b) hT
        (le_of_not_ge hlong) hv (fun t ht => by
          have h := (le_div_iff₀ hb).mp ht.2
          nlinarith), Or.inr ?_⟩
      have hstop : (crossingTraj (-b) x.state (x.state.speed / b)).speed = 0 := by
        simp only [crossingTraj]
        field_simp
        ring
      simp [hstop, h0]

theorem intersection_initial_inv {A b Vmin : ℝ} {s : Crossing} (h : BeforeCrossing Vmin s) :
    CrossingSceneInv A b Vmin s := by
  obtain ⟨pos, speed, posObs, vObs⟩ := s
  obtain ⟨rfl, hv, hp⟩ := h
  exact ⟨le_rfl, hv, Or.inr (Or.inl (by simpa [stopDist] using hp))⟩

/-- Journal Theorem 12 / archive "Cross intersection", safety: the robot and the obstacle are
never at the intersection together. -/
theorem intersection_verified (A b Vmin : ℝ) (ε : PosReal) (hA : 0 < A) (hb : 0 < b)
    (hVmin : 0 < Vmin) :
    (intersection A b Vmin ε hA hb).Verified
      (pre := fun x => BeforeCrossing Vmin x.state)
      (post := fun x => NoCollision x.state) where
  safe x hx y hy := by
    have h := (intersection_safety A b Vmin ε hA hb hVmin).ensures x
      (intersection_initial_inv hx) y hy
    obtain ⟨k, c, ⟨pos, speed, posObs, vObs⟩, t⟩ := y
    exact intersection_safe A b Vmin pos speed posObs vObs hb h
  timeLockFree x hx y hy := (intersection A b Vmin ε hA hb).timeLockFree_of_uniform ε.2
    (intersection_gain A b Vmin ε hA hb) (fun _ _ _ _ => by
      have h := (intersection_safety A b Vmin ε hA hb hVmin).ensures x
        (intersection_initial_inv hx) y hy
      obtain ⟨k, c, ⟨pos, speed, posObs, vObs⟩, t⟩ := y
      exact ⟨h.1, h.2.1⟩)
  nontrivial := ⟨⟨still hA hb, 0, ⟨-1, 0, 0, Vmin⟩, 0⟩, ⟨still hA hb, 0, ⟨0, 0, 0, Vmin⟩, 0⟩,
    ⟨rfl, le_rfl, by norm_num⟩, fun h => h rfl rfl⟩

end IJRR17.Structured
