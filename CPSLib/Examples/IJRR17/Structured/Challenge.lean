import CPSLib.Examples.IJRR17.Structured.Model

/-!
# Ground-Robot Obstacle Avoidance and Navigation (IJRR17): claims of the hybrid models

Every model is `Verified` from the paper's initial states: runs keep the paper's safety property
(safety), every run can go on in time (continuation), and the precondition and the postcondition
are not trivial. The liveness claims of the navigation models (Models 13 and 14) and a claim per
model that its tests are needed are in `Sanity/Challenge.lean`.

Distances, headings and velocity bounds use the Euclidean norm, as the journal does. The
assumptions on the constants (`Bounds`, `WaypointBounds`) and `UnitDirection` are those of
`CPSLib.Examples.IJRR17.Defs`, shared with `Direct/Challenge.lean`.

Differences from the claims of `Direct/Challenge.lean`:
- The obstacle's velocity is bounded by its type (`Disturbance`), so no initial state states it.
- Theorem 10 assumes that some obstacle is tracked. Without one, no state violates the
  postcondition, and no claim is `Verified`.
-/

open CPSLib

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

/-! ## Obstacle avoidance -/

/-- Journal Theorem 1 / archive "Theorem 1: Static safety". -/
theorem staticSafety_verified (A b Ω : ℝ) (ε : PosReal) (hBounds : Bounds A b 0 ε) :
    (staticSafety A b Ω ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => Separated x.state) := sorry

/-- Journal Theorem 2 / archive "Theorem 2: Passive safety". -/
theorem passiveSafety_verified (A b Vobs Ω : ℝ) (ε : PosReal) (hBounds : Bounds A b Vobs ε) :
    (passiveSafety A b Vobs Ω ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state) := sorry

/-- Journal Theorem 3 / archive "Theorem 3: Passive Friendly Safety". -/
theorem passiveFriendlySafety_verified (A b bObs τ Vobs Ω : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hτ : 0 ≤ τ) (hbObs : 0 < bObs) :
    (passiveFriendlySafety A b bObs τ Vobs Ω ε).Verified
      (pre := fun x => FriendlyInitial bObs τ Vobs x.state)
      (post := fun x => PassiveFriendlySafe bObs τ Vobs ε x.context.vObs x.state) := sorry

/-- Journal Theorem 4 / archive "Theorem 4: Passive orientation safety". -/
theorem passiveOrientationSafety_verified (A b Vobs Ω γ : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hγ : 0 < γ) :
    (passiveOrientationSafety A b Vobs Ω γ ε).Verified
      (pre := fun x => OrientationInitial x.state ∧ x.command.r ≠ 0)
      (post := fun x => OrientationSafe γ x.command.visible x.state) := sorry

/-- Journal Theorem 5 / archive "Passive safety with actual acceleration". -/
theorem actualAcceleration_verified (A b Vobs Ω : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) :
    (actualAcceleration A b Vobs Ω ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state) := sorry

/-- Journal Theorem 6 / archive "Passive safety despite location uncertainty". -/
theorem locationUncertainty_verified (A b Vobs Ω Δp : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hΔp : 0 ≤ Δp) :
    (locationUncertainty A b Vobs Ω Δp ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state) := sorry

/-- Journal Theorem 7 / archive "Passive safety despite actuator perturbation". -/
theorem actuatorUncertainty_verified (A b Vobs Ω Δa : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hΔa : 0 < Δa) (hΔa1 : Δa ≤ 1) :
    (actuatorUncertainty A b Vobs Ω Δa ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state) := sorry

/-- Journal Theorem 8 / archive "Passive safety despite velocity uncertainty". -/
theorem velocityUncertainty_verified (A b Vobs Ω Δs : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hΔs : 0 ≤ Δs) :
    (velocityUncertainty A b Vobs Ω Δs ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state) := sorry

/-- Journal Theorem 9 / archive "Passive safety for asynchronous controllers". -/
theorem asynchronous_verified (A b Vobs Ω : ℝ) (ε : PosReal) (hBounds : Bounds A b Vobs ε) :
    (asynchronous A b Vobs Ω ε).Verified
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state) := sorry

/-- Journal Theorem 10, with initial bounds on the tracked obstacles' velocities, for a nonempty
set of tracked obstacles. -/
theorem multipleObstacles_verified (A b Ω : ℝ) (ε : PosReal) (obsIds : Set Obstacle)
    (Vobs : Obstacle → ℝ) (hBounds : 0 ≤ A ∧ 0 < b ∧ 0 ≤ Ω) (hVobs : ∀ i ∈ obsIds, 0 ≤ Vobs i)
    (hTracked : obsIds.Nonempty) :
    (multipleObstacles A b Ω ε obsIds Vobs).Verified
      (pre := fun x =>
        NobsInitial x.state ∧ x.command.r ≠ 0 ∧ VelocitiesBounded obsIds Vobs x.context)
      (post := fun x => NobsSafe obsIds x.state) := sorry

/-! ## Navigation -/

/-- Journal Theorem 11 / archive "Theorem 11: Reach waypoint", safety: the robot stays before the
far boundary of the waypoint region. -/
theorem waypoint_verified (A b g Δg Vg : ℝ) (ε : PosReal) (hBounds : WaypointBounds A b ε Δg Vg) :
    (waypoint A b g Δg Vg ε).Verified
      (pre := fun x => BeforeWaypoint g Δg x.state)
      (post := fun x => BeforeFarBoundary g Δg x.state) := sorry

/-- Journal Theorem 12 / archive "Cross intersection", safety: the robot and the obstacle are
never at the intersection together. -/
theorem intersection_verified (A b Vmin : ℝ) (ε : PosReal) (hA : 0 < A) (hb : 0 < b)
    (hVmin : 0 < Vmin) :
    (intersection A b Vmin ε hA hb).Verified
      (pre := fun x => BeforeCrossing Vmin x.state)
      (post := fun x => NoCollision x.state) := sorry

end IJRR17.Structured
