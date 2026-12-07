import CPSLib.Examples.FM11.Structured.Model

/-!
# Highway Car Control Case Study (FM11): verified claims of the hybrid models

FM11's four models are `Verified`: runs from a safe state stay safe, every run can go on in time,
and the precondition and postcondition are not trivial. These are FM11's Propositions 1 to 3 and
Theorem 1 for the hybrid models, as `Direct/Challenge.lean` states them for the programs.
-/

open CPSLib

namespace FM11.Structured

/-! ## Specifications -/

/-- The specification, FM11's safe following on a configuration: the follower `f` is behind the
leader `l` and stops before the leader can, braking with `b` and `B` (`FM11.Car.IsBehind`). -/
def Following (b B : ℝ) (f l : Car) : Config Unit Accel OdeSt → Prop
  | ⟨_, _, (x, v), _⟩ => f.IsBehind l b B x v

/-- A safe lane of a fixed set of cars (`FM11.LaneSafe`): nonnegative velocities, distinct
positions, and each car safely behind its leader. -/
def GlcSafe (b B : ℝ) (cars : Finset Car) : Config Unit Accel OdeSt → Prop
  | ⟨_, _, (x, v), _⟩ => LaneSafe cars b B x v

/-- A safe lane whose cars are the context. -/
def LhcSafe (b B : ℝ) : Config (Finset Car) Accel OdeSt → Prop
  | ⟨cars, _, (x, v), _⟩ => LaneSafe cars b B x v

/-- Multi-lane safety invariant: every lane in `lanes` is `LaneSafe`. -/
def GhcSafe (b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car) : OdeSt → Prop
  | (x, v) => ∀ l ∈ lanes, LaneSafe (cars l) b B x v

/-! ## Verified claims -/

/-- FM11's local lane control, verified with safe following as precondition and postcondition:
- `safe`: every run from safe following keeps it;
- `continues`: whatever is decided on such a run, it can go on past every time;
- `nontrivial`: safe following can hold and can fail. -/
theorem llc_verified (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {f l : Car} (hfl : f ≠ l) :
    (llc A b B ε hA hb hbB f l).Verified (Following b B f l) (Following b B f l) := sorry

/-- FM11's global lane control, verified with a safe lane as precondition and postcondition:
- `safe`: every run from a safe lane keeps it safe;
- `continues`: whatever is decided on such a run, it can go on past every time;
- `nontrivial`: the lane can be safe, and it is not when its cars drive backwards. -/
theorem glc_verified (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {cars : Finset Car} (hCars : cars.Nonempty) :
    (glc A b B ε hbB cars).Verified (GlcSafe b B cars) (GlcSafe b B cars) := sorry

/-- FM11's local highway control, verified with a safe lane as precondition and postcondition,
while cars leave and enter it:
- `safe`: every run from a safe lane keeps the lane safe, whichever cars it holds;
- `continues`: whatever is decided on such a run, it can go on past every time;
- `nontrivial`: an empty lane is safe, and a car driving backwards is not. -/
theorem lhc_verified (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) :
    (lhc A b B ε hbB).Verified (LhcSafe b B) (LhcSafe b B) := sorry

/-- FM11's global highway control, verified with every lane safe as precondition and
postcondition:
- `safe`: every run from a safe highway keeps every lane safe;
- `continues`: whatever is decided on such a run, it can go on past every time;
- `nontrivial`: an empty highway is safe, and a car driving backwards in some lane is not. -/
theorem ghc_verified (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {lanes : Finset Lane} (hLanes : lanes.Nonempty) :
    (ghc A b B ε hbB lanes).Verified
      (fun x => GhcSafe b B lanes x.context x.state)
      (fun x => GhcSafe b B lanes x.context x.state) := sorry

end FM11.Structured
