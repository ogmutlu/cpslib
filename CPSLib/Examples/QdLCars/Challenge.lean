import CPSLib.Examples.QdLCars.Model

noncomputable section

open CPSLib

namespace QdLCars

theorem collision_freedom :
    ∀ active x v a,
      (∀ i ∈ active, ∀ j ∈ active,
        i ≠ j → Ordered x v a i j ∨ Ordered x v a j i) →
          ∀ res ∈ SetM.run (prog active x v a),
          ∀ i ∈ res.active, ∀ j ∈ res.active, i ≠ j → res.x i ≠ res.x j := sorry

end QdLCars
