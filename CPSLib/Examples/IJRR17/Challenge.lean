import CPSLib.Examples.IJRR17.Model

/-!
# Safety and Liveness Specifications for the IJRR17 Robot Models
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

/-- Archive Theorem 3's initial state, including stoppedness and bounded coarse
obstacle velocity. These are stronger than the printed formula (36). -/
@[reducible]
def FriendlyInitial (bo τ V : ℝ) (p d o v : Vec2) (s : ℝ) : Prop :=
  s = 0 ∧ friendlyMargin bo τ V < infNorm (p - o) ∧
    v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 ∧ UnitDirection d

/-- Exact polynomial/vector form of the archived safety-and-diamond target.
The robot is fixed in the separate obstacle-stopping program. The diamond is
conditional on clearance and velocity/direction consistency, not robot stoppedness. -/
@[reducible]
def PassiveFriendlySafe (bo τ V ε : ℝ) (p o v : Vec2) (s : ℝ) : Prop :=
  (0 < s → friendlyMargin bo τ V ^ 2 < distanceSq p o) ∧
  (∀ (so : ℝ) (do_ : Vec2),
    (0 ≤ so ∧ so ^ 2 = v 0 ^ 2 + v 1 ^ 2 ∧ so • do_ = v ∧
      friendlyMargin bo τ V ^ 2 < distanceSq p o) →
      ∃ res ∈ SetM.run (obstacle bo V ε do_ o so), 0 < distanceSq p res.1 ∧ res.2 = 0)

/-- Archive Theorem 11's parameter conditions, stronger than printed (69). -/
@[reducible]
def WaypointBounds (A b ε Δg Vg : ℝ) : Prop :=
  0 < A ∧ 0 < b ∧ 0 < ε ∧ 2 * A * ε ≤ Vg ∧ Vg * ε + stopDist b Vg < Δg

/-- Journal Theorem 1 / archive "Theorem 1: Static safety". -/
theorem dwss_safe :
    ∀ A b Ω ε p d o s ω r,
      Bounds A b 0 ε → Initial p d o s →
        ∀ res ∈ SetM.run (dwss A b Ω ε p d o s ω r),
          0 < distanceSq res.positiobstaclen res.o := sorry

/-- Journal Theorem 2 / archive "Theorem 2: Passive safety". -/
theorem dwps_safe :
    ∀ A b V Ω ε p d o v s ω r,
      Bounds A b V ε → Initial p d o s →
        ∀ res ∈ SetM.run (dwps A b V Ω ε p d o v s ω r),
          PassiveSafe res.positiobstacspeeden res.o res.s := sorry

/-- Journal Theorem 3, with the archive's explicit initial stoppedness,
coarse obstacle-speed bound, and its fixed-direction, bounded-braking diamond. -/
theorem dwpfs_safe :
    ∀ A b bo τ V Ω ε p d o v s ω r,
      Bounds A b V ε → 0 ≤ τ → 0 < bo → FriendlyInitial bo τ V p d o v s →
        ∀ res ∈ SetM.run (dwpfs A b bo τ V Ω ε p d o v s ω r),
          PassiveFriendlySafe bo τ V ε res.positiobstaclen respeed.o res.v res.s := sorry

/-- Journal Theorem 4 / archive "Theorem 4: Passive orientation safety". -/
theorem dwpos_safe :
    ∀ A b V ε γ p d o v s ω r β visible,
      Bounds A b V ε → 0 < γ →
      (Initial p d o s ∧ β = 0 ∧ r ≠ 0) →
        ∀ res ∈ SetM.run (dwpos A b V ε γ p d o v s ω r β visible),
          0 < res.speed → 0 < distanceSq res.positiobstaclen res.o ∨
            (¬0 < res.visible ∧ |res.β| < γ) := sorry

/-- Journal Theorem 5 / archive "Passive safety with actual acceleration". -/
theorem dwpsa_safe :
    ∀ A b V Ω ε p d o v s ω r,
      Bounds A b V ε → Initial p d o s →
        ∀ res ∈ SetM.run (dwpsa A b V Ω ε p d o v s ω r),
          PassiveSafe res.positiobstacspeeden res.o res.s := sorry

/-- Journal Theorem 6 / archive "Passive safety despite location uncertainty". -/
theorem dwpslu_safe :
    ∀ A b V Ω ε Δp p d o v s ω r,
      Bounds A b V ε → 0 ≤ Δp → Initial p d o s →
        ∀ res ∈ SetM.run (dwpslu A b V Ω ε Δp p d o v s ω r),
          PassiveSafe res.positiobstacspeeden res.o res.s := sorry

/-- Journal Theorem 7 / archive "Passive safety despite actuator perturbation". -/
theorem dwpsap_safe :
    ∀ A b V Ω ε Δa p d o v s ω r,
      Bounds A b V ε → 0 < Δa → Δa ≤ 1 → Initial p d o s →
        ∀ res ∈ SetM.run (dwpsap A b V Ω ε Δa p d o v s ω r),
          PassiveSafe res.positiobstacspeeden res.o res.s := sorry

/-- Journal Theorem 8 / archive "Passive safety despite velocity uncertainty". -/
theorem dwpsvu_safe :
    ∀ A b V Ω ε Δs p d o v s ω r,
      Bounds A b V ε → 0 ≤ Δs → Initial p d o s →
        ∀ res ∈ SetM.run (dwpsvu A b V Ω ε Δs p d o v s ω r),
          PassiveSafe res.positiobstacspeeden res.o res.s := sorry

/-- Journal Theorem 9 / archive "Passive safety for asynchronous controllers". -/
theorem dwpsns_safe :
    ∀ A b V Ω ε p d o v s ω r,
      Bounds A b V ε → Initial p d o s →
        ∀ res ∈ SetM.run (dwpsns A b V Ω ε p d o v s ω r),
          PassiveSafe res.positiobstacspeeden res.o res.s := sorry

/-- Journal Theorem 11, using the archive's parameter bounds: every successful
run stays below the far waypoint boundary, and some run enters the goal region. -/
theorem dwwp_live :
    ∀ A b ε g Δg Vg p s,
      WaypointBounds A b ε Δg Vg → (s = 0 ∧ p < g - Δg) →
        (∀ res ∈ SetM.run (dwwp A b ε g Δg Vg p s),
          res.p < g + Δg) ∧
        (∃ res ∈ SetM.run (dwwp A b ε g Δg Vg p s),
          g - Δg < res.p) := sorry

/-- Journal Theorem 12 / archive "Cross intersection": universal collision
exclusion at the intersection and existential successful crossing. -/
theorem dwcx_live :
    ∀ A b Vmin ε p s o v,
      (0 < A ∧ 0 < b ∧ 0 < ε ∧ 0 < Vmin) → (s = 0 ∧ Vmin ≤ v ∧ p < 0) →
        (∀ res ∈ SetM.run (dwcx A b Vmin ε p s o v),
          res.p = 0 → res.o ≠ 0) ∧
        (∃ res ∈ SetM.run (dwcx A b Vmin ε p s o v),
          0 < res.p) := sorry

end IJRR17
