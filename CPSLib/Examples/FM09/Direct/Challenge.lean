import CPSLib.Examples.FM09.Direct.Model

/-!
# Roundabout Collision Avoidance Case Study (FM09): safety specifications of the programs

The separation claims of the paper on the programs of `Direct/Model.lean`: NTRM's mutual
separation (Section 4.4) for a fleet of any size, and Theorem 1 for FTRM of two aircraft.
-/

open CPSLib

namespace FM09.Direct

/-!
## NTRM preserves pairwise separation
-/

/--
For any fleet size, initially mutually separated aircraft
remain separated after any NTRM run.
-/
theorem ntrm_safe :
    ∀ (n : ℕ) (p : ℝ) (x d : Fin n → Vec2),
      SeparatedMany p x →
        ∀ res ∈ SetM.run (ntrmProg p x d),
          SeparatedMany p res := sorry

/-!
## FTRM safety after complete iterations
-/

/--
Two initially far-separated aircraft with equal speeds remain separated by the protected
distance after any complete FTRM run (Theorem 1).
-/
theorem ftrm_end_safe :
    ∀ (p r : ℝ) (x d : Fin 2 → Vec2),
      0 ≤ p ∧ EqualSpeeds d ∧ 0 < r ∧ SeparatedMany (far p r) x →
        ∀ res ∈ SetM.run (ftrmProg p r x d),
          SeparatedMany p res.x := sorry

/-!
## FTRM safety within all intermediate states
-/

/--
Throughout safety for the FTRM of two aircraft: after any number of (incl. zero)
FTRM iterations, running any prefix of another FTRM iteration is safe.
-/
theorem ftrm_throughout_safe :
    ∀ (p r : ℝ) (x d : Fin 2 → Vec2),
      0 ≤ p ∧ EqualSpeeds d ∧ 0 < r ∧ SeparatedMany (far p r) x →
        ∀ st ∈ SetM.run (ftrmProg p r x d), ∀ k : Fin 5,
          ∀ res ∈ SetM.run (ftrmPrefixProg p st.r k st.x st.d),
          SeparatedMany p res := sorry

end FM09.Direct
