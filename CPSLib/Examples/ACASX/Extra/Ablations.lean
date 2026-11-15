import CPSLib.Examples.ACASX.Extra.Liveness
import CPSLib.Examples.ACASX.Extra.Sanity

/-!
# Model 1: false variants of `immediate_safe`

Each ablation proves the negation of an explicit weakened safety specification.
All counterexamples execute the original program. No failed tactic or timeout is
used as evidence of falsity, and no challenge proof is used.
-/

open CPSLib

namespace ACASX.Extra.Immediate

/-- Remove the initial safe-region assumption from the collision-avoidance conclusion. -/
def SafetyWithoutInitialRegion : Prop :=
  ∀ (rp hp rv alo : ℝ) (initial : Encounter) (advisory : Advisory),
    Bounds rp hp rv alo →
      ∀ res ∈ SetM.run (immediateResponseProg rp hp rv alo initial advisory),
        NoNMAC rp hp res.encounter

theorem without_initial_region_is_false : ¬SafetyWithoutInitialRegion := by
  intro claim
  have collision := claim 1 1 1 1 ⟨0, 0, 0⟩ climb (by norm_num [Bounds])
    _ (zero_iterations 1 1 1 1 ⟨0, 0, 0⟩ climb)
  norm_num [NoNMAC] at collision

/-- Replace the initial safe region by current separation, losing future protection. -/
def SafetyFromCurrentSeparation : Prop :=
  ∀ (rp hp rv alo : ℝ) (initial : Encounter) (advisory : Advisory),
    Bounds rp hp rv alo → NoNMAC rp hp initial →
      ∀ res ∈ SetM.run (immediateResponseProg rp hp rv alo initial advisory),
        NoNMAC rp hp res.encounter

/-- A currently separated encounter can coast compliantly into an NMAC. -/
theorem current_separation_is_insufficient : ¬SafetyFromCurrentSeparation := by
  intro claim
  have run := one_iteration 1 1 1 1 0 2 (⟨2, 0, 0⟩ : Encounter) climb
    (by norm_num) (fun _ _ => by norm_num [climb, Advisory.IsSatisfiedLo, Direction.sign])
  have collision := claim 1 1 1 1 ⟨2, 0, 0⟩ climb (by norm_num [Bounds])
    (by norm_num [NoNMAC]) _ run
  norm_num [NoNMAC, arrival, flight, displacement] at collision

/-- Weaken just `0 < alo` to `0 ≤ alo` in the theorem's parameter bounds. -/
def SafetyWithZeroAccelerationBound : Prop :=
  ∀ (rp hp rv alo : ℝ) (initial : Encounter) (advisory : Advisory),
    (0 ≤ rp ∧ 0 < hp ∧ 0 ≤ rv ∧ 0 ≤ alo) →
      advisory.LoSafeFor initial rp hp rv alo →
        ∀ res ∈ SetM.run (immediateResponseProg rp hp rv alo initial advisory),
          NoNMAC rp hp res.encounter

def falling : Encounter := ⟨0, -2, -2⟩

/-- Real division by zero makes the nominal predicate overlook the falling velocity. -/
theorem falling_is_safe_when_alo_zero : climb.LoSafeFor falling 1 1 0 0 := by
  intro t hn hpath
  rcases hpath with ⟨ht0, ht, _⟩ | ⟨_, rfl⟩
  · norm_num [climb, falling, Advisory.shortfallOf, Direction.sign] at ht
    linarith
  · right
    norm_num [climb, falling, AircraftSeparatedLo, Advisory.shortfallOf, Direction.sign]

/-- With `alo = 0`, an initially separated state satisfying `LoSafeFor` can collide. -/
theorem zero_acceleration_bound_is_insufficient : ¬SafetyWithZeroAccelerationBound := by
  intro claim
  have run := one_iteration 1 1 0 0 0 1 falling climb (by norm_num)
    (fun _ _ => by norm_num [climb, Advisory.IsSatisfiedLo, Direction.sign])
  have collision := claim 1 1 0 0 falling climb (by norm_num)
    falling_is_safe_when_alo_zero _ run
  norm_num [NoNMAC, arrival, flight, falling, displacement] at collision

end ACASX.Extra.Immediate
