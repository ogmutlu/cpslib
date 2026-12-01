import CPSLib.Examples.IJRR17.Extra.Model

/-!
# IJRR17 Corollaries and Theorem 10 Specifications

These corollaries cover imperfect trajectories and instantaneous velocity control.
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

/-- Archive "Corollary 1.2: Static safety with margin for imperfect trajectories":
the squared direction length is within `Δd` of one. -/
@[reducible]
def ApproxDirection (Δd : ℝ) (dir : Vec2) : Prop :=
  1 - Δd ≤ dir 0 ^ 2 + dir 1 ^ 2 ∧ dir 0 ^ 2 + dir 1 ^ 2 ≤ 1 + Δd

@[reducible]
def ImperfectInitial (Δd : ℝ) (pos dir posObs : Vec2) (speed : ℝ) : Prop :=
  speed = 0 ∧ 0 < ‖pos - posObs‖ ∧ ApproxDirection Δd dir

/-- Archive "Corollary 1.2: Static safety with margin for imperfect trajectories". -/
theorem dynamicWindowSS_imperfect_safe :
    ∀ A b Ω ε Δd pos dir posObs speed ω r,
      Bounds A b 0 ε → (0 ≤ Δd ∧ Δd ≤ 1) → ImperfectInitial Δd pos dir posObs speed →
        ∀ res ∈ SetM.run (dynamicWindowSS_imperfect A b Ω ε Δd pos dir posObs speed ω r),
          0 < ‖res.pos - res.posObs‖ := sorry

/-- Archive "Corollary 1.3: Static safety with margin for imperfect trajectories
(no division)", including its fixed initial angular velocity and radius. -/
theorem dynamicWindowSS_imperfectNoDiv_safe :
    ∀ A b Ω ε Δd pos dir posObs speed ω r,
      Bounds A b 0 ε → (0 ≤ Δd ∧ Δd ≤ 1) →
      (ImperfectInitial Δd pos dir posObs speed ∧ ω = 0 ∧ r = 1) →
        ∀ res ∈ SetM.run (dynamicWindowSS_imperfectNoDiv A b Ω ε Δd pos dir posObs speed ω r),
          0 < ‖res.pos - res.posObs‖ := sorry

/-- Archive "Corollary 1.1: Velocity-controlled passive safety". -/
theorem dynamicWindowPS_velocity_safe :
    ∀ Vobs Ω ε pos dir posObs vObs speed ω r,
      (0 ≤ Vobs ∧ 0 < ε) → Initial pos dir posObs speed →
        ∀ res ∈ SetM.run (dynamicWindowPS_velocity Vobs Ω ε pos dir posObs vObs speed ω r),
          PassiveSafe res.pos res.posObs res.speed := sorry

/-- Archive "Corollary 2: Velocity-controlled passive orientation safety". -/
theorem dynamicWindowPOS_velocity_safe :
    ∀ Vobs ε γ pos dir posObs vObs speed ω r β visible,
      (0 ≤ Vobs ∧ 0 < ε ∧ 0 < γ) → (Initial pos dir posObs speed ∧ β = 0 ∧ r ≠ 0) →
        ∀ res ∈ SetM.run (dynamicWindowPOS_velocity Vobs ε γ pos dir posObs vObs speed ω r β visible),
          0 < res.speed → 0 < ‖res.pos - res.posObs‖ ∨
            (res.visible = false ∧ |res.β| < γ) := sorry


end IJRR17
