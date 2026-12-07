import CPSLib.Examples.BouncingBall.Model

noncomputable section

open CPSLib

namespace BouncingBall

theorem aerodynamic_quantum_safe :
    ∀ g H c r x v, (x ≤ H ∧ v = 0 ∧ 0 ≤ x) ∧ (0 < g ∧ c ≤ 1 ∧ 0 ≤ c ∧ 0 ≤ r) →
        ∀ x_res ∈ SetM.run (prog g c r x v), 0 ≤ x_res ∧ x_res ≤ H := sorry

end BouncingBall
