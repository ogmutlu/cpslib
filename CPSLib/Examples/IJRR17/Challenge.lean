import CPSLib.Examples.IJRR17.Model

/-!
# Safety and Liveness Specifications for the IJRR17 Robot Models

Distances, headings and velocity bounds use the Euclidean norm, as the journal does. Where the
archive's assumptions differ from the printed ones, the statements follow the archive; the
differences are listed in `DEVIATIONS.md`.
-/

open CPSLib

namespace IJRR17

/-- The robot's heading is a unit vector. -/
@[reducible]
def UnitDirection (dir : Vec2) : Prop := ‖dir‖ = 1

/-- Bounds shared by archive Theorems 1--9. `Ω` only bounds steering choices. -/
@[reducible]
def Bounds (A b Vobs ε : ℝ) : Prop := 0 ≤ A ∧ 0 < b ∧ 0 ≤ Vobs ∧ 0 < ε

/-- The robot is stopped, apart from the obstacle, with a unit heading: the initial state of
archive Theorems 1, 2 and 5--9. -/
@[reducible]
def Initial (pos dir posObs : Vec2) (speed : ℝ) : Prop :=
  speed = 0 ∧ 0 < ‖pos - posObs‖ ∧ UnitDirection dir

/-- Passive safety, journal (26): no collision while the robot drives. -/
@[reducible]
def PassiveSafe (pos posObs : Vec2) (speed : ℝ) : Prop := 0 < speed → 0 < ‖pos - posObs‖

/-- The initial state of archive Theorem 3: the robot is stopped with a unit heading, the
obstacle is beyond its stopping distance `η_obs`, and its velocity is bounded. -/
@[reducible]
def FriendlyInitial (bObs τ Vobs : ℝ) (pos dir posObs vObs : Vec2) (speed : ℝ) : Prop :=
  speed = 0 ∧ friendlyMargin bObs τ Vobs < infNorm (pos - posObs) ∧
    ‖vObs‖ ≤ Vobs ∧ UnitDirection dir

/-- Passive-friendly safety, journal `ψ_pfs`. While driving, the robot keeps the obstacle's
stopping distance `η_obs`. From such a clearance, the refined obstacle of Model 5, moving with
the speed and direction of its current velocity, can come to a stop without a collision
(journal (35)); the robot does not move in that program. -/
@[reducible]
def PassiveFriendlySafe (bObs τ Vobs ε : ℝ) (pos posObs vObs : Vec2) (speed : ℝ) : Prop :=
  (0 < speed → friendlyMargin bObs τ Vobs < ‖pos - posObs‖) ∧
  (∀ (speedObs : ℝ) (dirObs : Vec2),
    speedObs = ‖vObs‖ → speedObs • dirObs = vObs →
      friendlyMargin bObs τ Vobs < ‖pos - posObs‖ →
      ∃ res ∈ SetM.run (obstacleProg bObs Vobs ε dirObs posObs speedObs),
        0 < ‖pos - res.1‖ ∧ res.2 = 0)

/-- The parameter conditions of archive Theorem 11. -/
@[reducible]
def WaypointBounds (A b ε Δg Vg : ℝ) : Prop :=
  0 < A ∧ 0 < b ∧ 0 < ε ∧ 2 * A * ε ≤ Vg ∧ Vg * ε + stopDist b Vg < Δg

/-- Journal Theorem 1 / archive "Theorem 1: Static safety". -/
theorem dynamicWindowSS_safe :
    ∀ A b Ω ε pos dir posObs speed ω r,
      Bounds A b 0 ε → Initial pos dir posObs speed →
        ∀ res ∈ SetM.run (dynamicWindowSS A b Ω ε pos dir posObs speed ω r),
          0 < ‖res.pos - res.posObs‖ := sorry

/-- Journal Theorem 2 / archive "Theorem 2: Passive safety". -/
theorem dynamicWindowPS_safe :
    ∀ A b Vobs Ω ε pos dir posObs vObs speed ω r,
      Bounds A b Vobs ε → Initial pos dir posObs speed →
        ∀ res ∈ SetM.run (dynamicWindowPS A b Vobs Ω ε pos dir posObs vObs speed ω r),
          PassiveSafe res.pos res.posObs res.speed := sorry

/-- Journal Theorem 3 / archive "Theorem 3: Passive Friendly Safety". -/
theorem dynamicWindowPFS_safe :
    ∀ A b bObs τ Vobs Ω ε pos dir posObs vObs speed ω r,
      Bounds A b Vobs ε → 0 ≤ τ → 0 < bObs → FriendlyInitial bObs τ Vobs pos dir posObs vObs speed →
        ∀ res ∈ SetM.run (dynamicWindowPFS A b bObs τ Vobs Ω ε pos dir posObs vObs speed ω r),
          PassiveFriendlySafe bObs τ Vobs ε res.pos res.posObs res.vObs res.speed := sorry

/-- Journal Theorem 4 / archive "Theorem 4: Passive orientation safety". -/
theorem dynamicWindowPOS_safe :
    ∀ A b Vobs Ω ε γ pos dir posObs vObs speed ω r β visible,
      Bounds A b Vobs ε → 0 < γ →
      (Initial pos dir posObs speed ∧ β = 0 ∧ r ≠ 0) →
        ∀ res ∈ SetM.run (dynamicWindowPOS A b Vobs Ω ε γ pos dir posObs vObs speed ω r β visible),
          0 < res.speed → 0 < ‖res.pos - res.posObs‖ ∨
            (res.visible = false ∧ |res.β| < γ) := sorry

/-- Journal Theorem 5 / archive "Passive safety with actual acceleration". -/
theorem dynamicWindowPSA_safe :
    ∀ A b Vobs Ω ε pos dir posObs vObs speed ω r,
      Bounds A b Vobs ε → Initial pos dir posObs speed →
        ∀ res ∈ SetM.run (dynamicWindowPSA A b Vobs Ω ε pos dir posObs vObs speed ω r),
          PassiveSafe res.pos res.posObs res.speed := sorry

/-- Journal Theorem 6 / archive "Passive safety despite location uncertainty". -/
theorem dynamicWindowPSLU_safe :
    ∀ A b Vobs Ω ε Δp pos dir posObs vObs speed ω r,
      Bounds A b Vobs ε → 0 ≤ Δp → Initial pos dir posObs speed →
        ∀ res ∈ SetM.run (dynamicWindowPSLU A b Vobs Ω ε Δp pos dir posObs vObs speed ω r),
          PassiveSafe res.pos res.posObs res.speed := sorry

/-- Journal Theorem 7 / archive "Passive safety despite actuator perturbation". -/
theorem dynamicWindowPSAP_safe :
    ∀ A b Vobs Ω ε Δa pos dir posObs vObs speed ω r,
      Bounds A b Vobs ε → 0 < Δa → Δa ≤ 1 → Initial pos dir posObs speed →
        ∀ res ∈ SetM.run (dynamicWindowPSAP A b Vobs Ω ε Δa pos dir posObs vObs speed ω r),
          PassiveSafe res.pos res.posObs res.speed := sorry

/-- Journal Theorem 8 / archive "Passive safety despite velocity uncertainty". -/
theorem dynamicWindowPSVU_safe :
    ∀ A b Vobs Ω ε Δs pos dir posObs vObs speed ω r,
      Bounds A b Vobs ε → 0 ≤ Δs → Initial pos dir posObs speed →
        ∀ res ∈ SetM.run (dynamicWindowPSVU A b Vobs Ω ε Δs pos dir posObs vObs speed ω r),
          PassiveSafe res.pos res.posObs res.speed := sorry

/-- Journal Theorem 9 / archive "Passive safety for asynchronous controllers". -/
theorem dynamicWindowPSNS_safe :
    ∀ A b Vobs Ω ε pos dir posObs vObs speed ω r,
      Bounds A b Vobs ε → Initial pos dir posObs speed →
        ∀ res ∈ SetM.run (dynamicWindowPSNS A b Vobs Ω ε pos dir posObs vObs speed ω r),
          PassiveSafe res.pos res.posObs res.speed := sorry

namespace Theorem10

/-- Journal Theorem 10, with initial bounds on the tracked obstacles' velocities. -/
theorem dynamicWindowNobs_safe :
    ∀ A b Ω ε (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
      (pos dir : Vec2) (posObs vObs : Obstacle → Vec2) speed ω r,
      (0 ≤ A ∧ 0 < b ∧ 0 ≤ Ω ∧ 0 < ε) → (∀ i ∈ obsIds, 0 ≤ Vobs i) →
      (speed = 0 ∧ r ≠ 0 ∧ UnitDirection dir) → (∀ i ∈ obsIds, ‖vObs i‖ ≤ Vobs i) →
        ∀ res ∈ SetM.run (dynamicWindowNobs A b Ω ε obsIds Vobs pos dir posObs vObs speed ω r),
          res.speed ≠ 0 → ∀ i ∈ obsIds, 0 < infNorm (res.pos - res.posObs i) := sorry

end Theorem10

/-- Journal Theorem 11 / archive "Theorem 11: Reach waypoint": every successful run stays
below the far waypoint boundary, and some run enters the goal region. -/
theorem dynamicWindowWP_live :
    ∀ A b ε g Δg Vg pos speed,
      WaypointBounds A b ε Δg Vg → (speed = 0 ∧ pos < g - Δg) →
        (∀ res ∈ SetM.run (dynamicWindowWP A b ε g Δg Vg pos speed),
          res.pos < g + Δg) ∧
        (∃ res ∈ SetM.run (dynamicWindowWP A b ε g Δg Vg pos speed),
          g - Δg < res.pos) := sorry

/-- Journal Theorem 12 / archive "Cross intersection": universal collision
exclusion at the intersection and existential successful crossing. -/
theorem dynamicWindowCX_live :
    ∀ A b Vmin ε pos speed posObs vObs,
      (0 < A ∧ 0 < b ∧ 0 < ε ∧ 0 < Vmin) → (speed = 0 ∧ Vmin ≤ vObs ∧ pos < 0) →
        (∀ res ∈ SetM.run (dynamicWindowCX A b Vmin ε pos speed posObs vObs),
          res.pos = 0 → res.posObs ≠ 0) ∧
        (∃ res ∈ SetM.run (dynamicWindowCX A b Vmin ε pos speed posObs vObs),
          0 < res.pos) := sorry

end IJRR17
