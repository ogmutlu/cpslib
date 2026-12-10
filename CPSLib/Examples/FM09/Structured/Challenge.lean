import CPSLib.Examples.FM09.Structured.Model

/-!
# Roundabout Collision Avoidance Case Study (FM09): claims of the hybrid models

NTRM is `Verified` with pairwise separation as precondition and postcondition: the paper's
mutual separation (Section 4.4), here for every state of every run, for a fleet of any size.

FTRM, for two aircraft, is safe from free flight: the two aircraft stay separated at every time
of every run. It is not `Verified`: some conflicts cannot be resolved, and a run gets stuck in
free flight (`ftrm_stuck`), even from the paper's precondition.

`Sanity/Challenge.lean` adds that the guarded decisions of both models can be taken
(`CanReach`), and that FTRM's test of far separation is needed (`ControllerNeeded`).
-/

noncomputable section

open CPSLib

namespace FM09.Structured

/-! ## Specifications -/

/-- Pairwise separation `S(p)` of the fleet (Eq. (1)), under any advisory. -/
def Separation (n : ℕ) (p : ℝ) {A : Type} : Config (TurnRates n) A (xd n) → Prop
  | ⟨_, _, (x, _), _⟩ => SeparatedMany p x

/-- FTRM starts in free flight: the aircraft are separated, and the radius of the last roundabout
is not negative. -/
def FtrmStart (p : ℝ) : Config (TurnRates 2) FtrmAdvisory (xd 2) → Prop
  | ⟨_, .free r, (x, _), _⟩ => 0 ≤ r ∧ SeparatedMany p x
  | ⟨_, .entry _, _, _⟩ => False
  | ⟨_, .circle _, _, _⟩ => False
  | ⟨_, .exit _, _, _⟩ => False

/-- The paper's precondition of Theorem 1 (`ψ` in Fig. 10): free flight with equal speeds, a
positive radius and far separation. -/
def FtrmFarStart (p : ℝ) : Config (TurnRates 2) FtrmAdvisory (xd 2) → Prop
  | ⟨_, .free r, (x, d), _⟩ => 0 < r ∧ EqualSpeeds d ∧ SeparatedMany (far p r) x
  | ⟨_, .entry _, _, _⟩ => False
  | ⟨_, .circle _, _, _⟩ => False
  | ⟨_, .exit _, _, _⟩ => False

/-! ## NTRM -/

/-- NTRM, verified with pairwise separation as precondition and postcondition, for a fleet of at
least two aircraft and a positive protected distance:
- `safe`: every run from a separated fleet keeps it separated, at every time;
- `timeLockFree`: whatever the pilots and the controller choose on such a run, it can go on past
  every time;
- `nontrivial`: a fleet can be separated, and two aircraft at one place are not. -/
theorem ntrm_verified (p : ℝ) (hp : 0 < p) (n : ℕ) (hn : 2 ≤ n) :
    (ntrm p n).Verified (Separation n p) (Separation n p) := sorry

/-! ## FTRM -/

/-- FTRM is safe: every run from free flight keeps the two aircraft separated, at every time.
It is not `Verified`, since a run can be stuck (`ftrm_stuck`). -/
theorem ftrm_safe (p : ℝ) (hp : 0 < p) :
    ∀ x, FtrmStart p x → ∀ y ∈ SetM.run ((ftrm p).program x), Separation 2 p y := sorry

/-- A run of FTRM can be stuck, even from the paper's precondition. Two aircraft on parallel
courses in opposite directions, at the boundary of far separation and approaching each other,
cannot fly on freely: whatever the turn rates, the distance shrinks at once and leaves the
domain. Nor can they negotiate a roundabout: `ConditionC` needs flight paths that meet. -/
theorem ftrm_stuck (p : ℝ) (hp : 0 < p) :
    ∃ x, FtrmFarStart p x ∧ ∃ y ∈ SetM.run ((ftrm p).program x), ¬ (ftrm p).TimeLockFree y := sorry

/-- So no claim about FTRM from the paper's precondition is `Verified`, whatever its
postcondition. -/
theorem ftrm_not_verified (p : ℝ) (hp : 0 < p)
    (post : Config (TurnRates 2) FtrmAdvisory (xd 2) → Prop) :
    ¬ (ftrm p).Verified (FtrmFarStart p) post := sorry

end FM09.Structured
