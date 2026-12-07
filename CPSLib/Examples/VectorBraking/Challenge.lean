import CPSLib.Examples.VectorBraking.Model

noncomputable section

open CPSLib

namespace VectorBraking

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open scoped RealInnerProductSpace

theorem vector_braking_safe :
    ∀ B v (x : V),
      0 < B ∧ 0 < v ∧ v ^ 2 / (2 * B) < ‖x‖ →
        ∀ x_res ∈ SetM.run (prog B v x), x_res ≠ 0 := sorry

end VectorBraking
