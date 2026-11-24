import CPSLib.Core.ODE
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace CPSLib

open Std.WP

/-- An initially negative observable stays negative if its derivative is strictly
negative at every domain state where the observable is nonnegative. -/
theorem noCrossing
    [Evolvable α σ] {ode : α} {domain pre : σ → Prop}
    (gap gap' : σ → ℝ)
    (hPrime : HasPrime (Evolvable.denotation ode) domain gap gap')
    (hInit : ∀ st, pre st → gap st < 0)
    (hInward : ∀ st, domain st → 0 ≤ gap st → gap' st < 0) :
    Ensures (evolve ode domain) pre (fun st => gap st < 0) := by
  intro initial hInitial
  apply Triple.iff.mp (evolveSemantic_spec (Q := fun st => gap st < 0)
    (Evolvable.denotation ode) domain initial)
  intro duration hDuration path hEvolution
  have hDeriv := hPrime path _ hEvolution.2.2 hEvolution.2.1
  have hContinuous : ContinuousOn (gap ∘ path) (Set.Icc 0 duration) :=
    fun t ht => (hDeriv t ht).continuousWithinAt
  obtain ⟨t, ht, hMax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hDuration) hContinuous
  by_contra hFinal
  have hGap : 0 ≤ gap (path t) := (not_lt.mp hFinal).trans (hMax ⟨hDuration, le_rfl⟩)
  have hTime : 0 < t := by
    apply lt_of_le_of_ne ht.1
    rintro rfl
    exact (not_lt_of_ge hGap) (hEvolution.1 ▸ hInit initial hInitial)
  have hTangent : (0 : ℝ) - t ∈ posTangentConeAt (Set.Icc 0 duration) t :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0 : ℝ) duration).segment_subset ht ⟨le_rfl, hDuration⟩)
  have hSlope : -t * gap' (path t) ≤ 0 := by
    simpa using hMax.isLocalMaxOn.hasFDerivWithinAt_nonpos
      (hDeriv t ht).hasFDerivWithinAt hTangent
  exact (not_lt_of_ge hSlope)
    (mul_pos_of_neg_of_neg (neg_neg_of_pos hTime) (hInward _ (hEvolution.2.1 t ht) hGap))

end CPSLib
