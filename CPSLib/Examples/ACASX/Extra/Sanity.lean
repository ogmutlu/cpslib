import CPSLib.Examples.ACASX.Challenge
import CPSLib.Examples.ACASX.Extra.Liveness

/-!
# Model 1: sanity checks on the original specification

The imports expose the exact `Bounds` and `NoNMAC` used in `immediate_safe`.
No theorem here uses the admitted challenge theorem as a premise.
-/

namespace ACASX.Extra.Immediate

def climb : Advisory := ⟨.up, 0⟩
def descend : Advisory := ⟨.down, 0⟩
def below : Encounter := ⟨0, -2, 0⟩
def above : Encounter := ⟨0, 2, 0⟩

/-- The nominal reference actually includes the initial displacement. -/
theorem displacement_at_zero (advisory : Advisory) (alo v : ℝ) (ha : 0 < alo) :
    advisory.DisplacementLo alo v 0 0 := by
  by_cases hs : advisory.shortfallOf v = 0
  · simp [Advisory.DisplacementLo, hs]
  · exact Or.inl ⟨le_rfl,
      div_pos (lt_of_le_of_ne (le_max_left _ _) (Ne.symm hs)) ha,
      by simp [displacement]⟩

/-- Initial safety is substantive: the safe region implies the challenge's `NoNMAC`. -/
theorem safe_implies_initial_separation (advisory : Advisory) (initial : Encounter)
    (rp hp rv alo : ℝ) (ha : 0 < alo)
    (safe : advisory.LoSafeFor initial rp hp rv alo) : NoNMAC rp hp initial := by
  have h := safe 0 0 (displacement_at_zero advisory alo initial.v ha)
  simp only [AircraftSeparatedLo, mul_zero, sub_zero] at h
  rcases h with horizontal | vertical
  · exact Or.inl horizontal
  · right
    rcases advisory with ⟨direction, targetv⟩
    cases direction with
    | up =>
      simp only [Direction.sign, one_mul] at vertical
      exact lt_of_lt_of_le (by linarith) (neg_le_abs initial.h)
    | down =>
      simp only [Direction.sign, neg_one_mul] at vertical
      exact lt_of_lt_of_le (by linarith) (le_abs_self initial.h)

/-- An inhabited upward safe region, including horizontal overlap. -/
theorem below_safe (rp rv : ℝ) : climb.LoSafeFor below rp 1 rv 1 := by
  intro t hn hpath
  rcases hpath with ⟨ht0, ht, _⟩ | ⟨_, rfl⟩
  · norm_num [climb, below, Advisory.shortfallOf, Direction.sign] at ht
    linarith
  · right
    norm_num [climb, below, AircraftSeparatedLo, Advisory.shortfallOf, Direction.sign]

/-- The downward case has the opposite sign for relative altitude. -/
theorem above_safe (rp rv : ℝ) : descend.LoSafeFor above rp 1 rv 1 := by
  intro t hn hpath
  rcases hpath with ⟨ht0, ht, _⟩ | ⟨_, rfl⟩
  · norm_num [descend, above, Advisory.shortfallOf, Direction.sign] at ht
    linarith
  · right
    norm_num [descend, above, AircraftSeparatedLo, Advisory.shortfallOf, Direction.sign]

/-- The full precondition of `immediate_safe` is inhabited in both directions. -/
theorem preconditions_inhabited :
    Bounds 1 1 1 1 ∧ climb.LoSafeFor below 1 1 1 1 ∧
      descend.LoSafeFor above 1 1 1 1 := by
  exact ⟨by norm_num [Bounds], below_safe _ _, above_safe _ _⟩

/-- A safe initial state has a compliant execution with an actual change of range. -/
theorem safe_progress_witness :
    Bounds 1 1 1 1 ∧ climb.LoSafeFor below 1 1 1 1 ∧
      (⟨arrival below 1 1 1, climb⟩ : Result) ∈
        SetM.run (immediateResponseProg 1 1 1 1 below climb) ∧
      (arrival below 1 1 1).r < below.r := by
  exact ⟨by norm_num [Bounds], below_safe _ _,
    one_iteration _ _ _ _ _ _ _ _ (by norm_num)
      (fun t _ => by simpa [climb, Direction.sign] using
        directed_acceleration_complies climb (below.v + 1 * t) 1),
    positive_duration_changes_range below 1 1 1 (by norm_num) (by norm_num)⟩

end ACASX.Extra.Immediate
