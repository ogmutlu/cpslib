import CPSLib.Examples.FM11.Structured.Model

/-!
# Highway Car Control Case Study (FM11): verified claims of the hybrid models

FM11's four models are `Verified`: runs from a safe state stay safe, every run can go on in time,
and the precondition and postcondition are not trivial. These are FM11's Propositions 1 to 3 and
Theorem 1 for the hybrid models, with the pre- and postconditions `Direct/Challenge.lean` states
for the programs: the lane theorems start from a safe lane and end in a safe lane whose cars are
safely behind all their successive leaders.
-/

open CPSLib

namespace FM11.Structured

/-! ## Specifications -/

/-- Safe following, FM11's `Car.IsBehind`: the follower `f` is behind the leader `l` and stops
before the leader can, braking with `b` and `B`. -/
def Following (b B : ℝ) (f l : Car) : OdeSt → Prop
  | (x, v) => f.IsBehind l b B x v

/-- A safe lane (`FM11.LaneSafe`): nonnegative velocities, distinct positions, and each car safely
behind its leader. -/
def SafeLane (b B : ℝ) (cars : Finset Car) : OdeSt → Prop
  | (x, v) => LaneSafe cars b B x v

/-- The postcondition of FM11's lane theorems: the lane is safe, and every car is safely behind
all its successive leaders, FM11's `i << L*(i)` (`Car.IsBehindLStar`). -/
def SafeLaneStar (b B : ℝ) (cars : Finset Car) : OdeSt → Prop
  | (x, v) => LaneSafe cars b B x v ∧ ∀ i ∈ cars, i.IsBehindLStar cars b B x v

/-- Every lane of the highway is safe. -/
def SafeHighway (b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car) : OdeSt → Prop
  | state => ∀ l ∈ lanes, SafeLane b B (cars l) state

/-- The postcondition of FM11's highway theorem: every lane is safe, and in every lane each car
is safely behind all its successive leaders. -/
def SafeHighwayStar (b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car) : OdeSt → Prop
  | state => ∀ l ∈ lanes, SafeLaneStar b B (cars l) state

/-! ## Verified claims -/

/-- Proposition 1 as a verified claim: local lane control keeps safe following. -/
theorem llc_verified (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {f l : Car} (hfl : f ≠ l) :
    (llc A b B ε hA hb hbB f l).Verified
      (pre := fun x => Following b B f l x.state)
      (post := fun x => Following b B f l x.state) where
  safe := sorry
  timeLockFree := sorry
  nontrivial := sorry

/-- Proposition 2 as a verified claim: global lane control keeps a fixed lane safe. -/
theorem glc_verified (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {cars : Finset Car} (hCars : cars.Nonempty) :
    (glc A b B ε hbB cars).Verified
      (pre := fun x => SafeLane b B cars x.state)
      (post := fun x => SafeLaneStar b B cars x.state) where
  safe := sorry
  timeLockFree := sorry
  nontrivial := sorry

/-- Proposition 3 as a verified claim: local highway control keeps the lane safe while cars leave
and enter it. -/
theorem lhc_verified (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) :
    (lhc A b B ε hbB).Verified
      (pre := fun x => SafeLane b B x.context x.state)
      (post := fun x => SafeLaneStar b B x.context x.state) where
  safe := sorry
  timeLockFree := sorry
  nontrivial := sorry

/-- Theorem 1 as a verified claim: global highway control keeps every lane safe while cars leave
and enter the lanes. -/
theorem ghc_verified (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {lanes : Finset Lane} (hLanes : lanes.Nonempty) :
    (ghc A b B ε hbB lanes).Verified
      (pre := fun x => SafeHighway b B lanes x.context x.state)
      (post := fun x => SafeHighwayStar b B lanes x.context x.state) where
  safe := sorry
  timeLockFree := sorry
  nontrivial := sorry

end FM11.Structured
