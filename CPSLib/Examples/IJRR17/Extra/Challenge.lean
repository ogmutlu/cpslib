import CPSLib.Examples.IJRR17.Extra.Model

/-!
# IJRR17 Corollaries and Theorem 10 Specifications

Theorem 10 is stated with the initial obstacle-velocity bounds required by its
safety proof. The counterexample to the printed claim is in `Counterexample.lean`.
-/

open CPSLib

namespace IJRR17

@[reducible]
def UnitDirection (d : Vec2) : Prop := d 0 ^ 2 + d 1 ^ 2 = 1

/-- Bounds shared by archive Theorems 1--9. `Ω` only bounds steering choices. -/
@[reducible]
def Bounds (A b V ε : ℝ) : Prop := 0 ≤ A ∧ 0 < b ∧ 0 ≤ V ∧ 0 < ε

/-- Initial state of archive Theorems 1, 2, and 5--9 (no extra radius assumption). -/
@[reducible]
def Initial (p d o : Vec2) (s : ℝ) : Prop :=
  s = 0 ∧ 0 < distanceSq p o ∧ UnitDirection d

/-- The shared collision-exclusion target, journal (26), archive Theorems 2, 5--9. -/
@[reducible]
def PassiveSafe (p o : Vec2) (s : ℝ) : Prop := 0 < s → 0 < distanceSq p o

/-- Archive "Corollary 1.2: Static safety with margin for imperfect trajectories":
the squared direction length is within `Δd` of one. -/
@[reducible]
def ApproxDirection (Δd : ℝ) (d : Vec2) : Prop :=
  1 - Δd ≤ d 0 ^ 2 + d 1 ^ 2 ∧ d 0 ^ 2 + d 1 ^ 2 ≤ 1 + Δd

@[reducible]
def ImperfectInitial (Δd : ℝ) (p d o : Vec2) (s : ℝ) : Prop :=
  s = 0 ∧ 0 < distanceSq p o ∧ ApproxDirection Δd d

/-- Archive "Corollary 1.2: Static safety with margin for imperfect trajectories". -/
theorem dwss_imperfect_safe :
    ∀ A b Ω ε Δd p d o s ω r,
      Bounds A b 0 ε → (0 ≤ Δd ∧ Δd ≤ 1) → ImperfectInitial Δd p d o s →
        ∀ res ∈ SetM.run (dwss_imperfect A b Ω ε Δd p d o s ω r),
          0 < distanceSq res.positiobstaclen res.o := sorry

/-- Archive "Corollary 1.3: Static safety with margin for imperfect trajectories
(no division)", including its fixed initial angular velocity and radius. -/
theorem dwss_imperfect_no_div_safe :
    ∀ A b Ω ε Δd p d o s ω r,
      Bounds A b 0 ε → (0 ≤ Δd ∧ Δd ≤ 1) →
      (ImperfectInitial Δd p d o s ∧ ω = 0 ∧ r = 1) →
        ∀ res ∈ SetM.run (dwss_imperfect_no_div A b Ω ε Δd p d o s ω r),
          0 < distanceSq res.positiobstaclen res.o := sorry

/-- Archive "Corollary 1.1: Velocity-controlled passive safety". -/
theorem dwps_velocity_safe :
    ∀ V Ω ε p d o v s ω r,
      (0 ≤ V ∧ 0 < ε) → Initial p d o s →
        ∀ res ∈ SetM.run (dwps_velocity V Ω ε p d o v s ω r),
          PassiveSafe res.positiobstacspeeden res.o res.s := sorry

/-- Archive "Corollary 2: Velocity-controlled passive orientation safety". -/
theorem dwpos_velocity_safe :
    ∀ V ε γ p d o v s ω r β visible,
      (0 ≤ V ∧ 0 < ε ∧ 0 < γ) → (Initial p d o s ∧ β = 0 ∧ r ≠ 0) →
        ∀ res ∈ SetM.run (dwpos_velocity V ε γ p d o v s ω r β visible),
          0 < res.speed → 0 < distanceSq res.positiobstaclen res.o ∨
            (¬0 < res.visible ∧ |res.β| < γ) := sorry

namespace Theorem10

theorem safe_of_initial_velocity_bounds :
    ∀ A b Ω ε (O : Set Obstacle) (V : Obstacle → ℝ)
      (p d : Vec2) (o v : Obstacle → Vec2) s ω r,
      (0 ≤ A ∧ 0 < b ∧ 0 ≤ Ω ∧ 0 < ε) → (∀ i ∈ O, 0 ≤ V i) →
      (s = 0 ∧ r ≠ 0 ∧ UnitDirection d) → (∀ i ∈ O, ‖v i‖ ≤ V i) →
        ∀ res ∈ SetM.run (dwnobs A b Ω ε O V p d o v s ω r),
          res.s ≠ 0 → ∀ i ∈ O, 0 < infNorm (res.p - res.o i) := sorry

end Theorem10

end IJRR17
