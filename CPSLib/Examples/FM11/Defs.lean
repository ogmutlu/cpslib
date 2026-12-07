import CPSLib.Core.Semantics

/-!
# Highway Car Control Case Study (FM11): shared definitions

The FM11 case study develops four controllers: a follower and leader in one lane,
a fixed population in one lane, a changing population in one lane, and a changing
population across several lanes. Each controller alternates discrete acceleration
choices with continuous car motion.

This file holds what both formulations of the case study use: safe following and lane order,
the response-time test `Safe_ε`, and the population changes. Each formulation writes its own
controllers and the cars' motion next to its models:
- `Direct/`: the paper's Models 1 to 4, transcribed directly as programs, with the motion as
  FM11's differential equation `dyn`.
- `Structured/`: the same four models as time-triggered models of `CPSLib.Stdlib.Models`, with
  the motion as the plant of each model.
-/

noncomputable section

open CPSLib

namespace FM11

/-!
## Car state and braking parameters

Cars are identified by natural number indices. The `Car → ℝ` functions `x`, `v`, and
`a` give their positions, velocities, and accelerations along the road. A finite set
`cars` records which cars participate in a lane.

The controller parameters are maximum acceleration `A`, minimum guaranteed braking
magnitude `b`, maximum braking magnitude `B`, and maximum time `ε` between control
updates. The safety specifications assume `0 ≤ A`, `0 < b ≤ B`, and `0 < ε`.
-/

abbrev Car := ℕ

/-!
## Safe following and lane order

Safe following depends on braking distances as well as position. For distinct cars,
`f.IsBehind l b B x v` requires the follower to be strictly behind the leader and
to stop short of the leader's stopping position under the respective braking bounds.
It also requires both velocities to be nonnegative.

The relation `l.IsLeaderOf i cars x` identifies the next car ahead, with no participating
car between the two. It is a relation rather than a total function: the frontmost car
has no leader.
-/

/--
The relation `f << l` from Section 5.2.
-/
@[reducible]
def Car.IsBehind (f l : Car) (b B : ℝ) (x v : Car → ℝ) : Prop :=
  (x f ≤ x l) ∧
    (f ≠ l →
      (x f < x l ∧ x f + (v f ^ 2) / (2 * b) < x l + (v l ^ 2) / (2 * B) ∧
      v f ≥ 0 ∧ v l ≥ 0))

/--
The car `l = L(i)` is the leader of car `i`. Represented as a relation rather than a
function. The condition `i ∈ cars ∧ l ∈ cars`, implicit in the paper, is explicit here.
-/
@[reducible]
def Car.IsLeaderOf (l i : Car) (cars : Finset Car) (x : Car → ℝ) : Prop :=
  i ∈ cars ∧ l ∈ cars ∧ x i < x l ∧ ∀ k ∈ cars,
    (k ≠ i ∧ k ≠ l) → (x k < x i ∨ x l < x k)

/--
The relation `i << L(i)` from Section 5.2. Car `i` is safely behind its leader.
-/
@[reducible]
def Car.IsBehindItsLeader (i : Car) (cars : Finset Car) (b B : ℝ)
    (x v : Car → ℝ) : Prop :=
  ∀ l ∈ cars, l.IsLeaderOf i cars x → i.IsBehind l b B x v

/--
Lane safety: nonnegative velocities, distinct positions, and each car safely
behind its leader. This combined predicate is not present in the paper.
-/
@[reducible]
def LaneSafe (cars : Finset Car) (b B : ℝ) (x v : Car → ℝ) : Prop :=
  (∀ i ∈ cars, 0 ≤ v i) ∧
  (∀ i ∈ cars, ∀ j ∈ cars, i ≠ j → x i ≠ x j) ∧
  (∀ i ∈ cars, i.IsBehindItsLeader cars b B x v)

/--
The relation `i << L*(i)` from Section 6.2.
Car `i` is safely behind every car `l = L^n(i)` for some `n ≥ 0`.
-/
@[reducible]
def Car.IsBehindLStar (i : Car) (cars : Finset Car) (b B : ℝ)
    (x v : Car → ℝ) : Prop :=
  ∀ k ∈
    (SetM.run do
    let mut k := i
    let n ← choose ℕ
    for _ in [:n] do
      let l ← chooseFrom {l | l.IsLeaderOf k cars x} -- L(k)
      k := l
    return k),
  i.IsBehind k b B x v

/--
Following-distance test allowing an acceleration choice until the next update.
-/
@[reducible]
def Safe_ε (A b B ε : ℝ) (x v : Car → ℝ) (f l : Car) : Prop :=
  x f + (v f ^ 2) / (2 * b) + (A / b + 1) * (A / 2 * ε ^ 2 + ε * v f) <
    x l + v l ^ 2 / (2 * B)

/-!
## Population changes

On a highway the population changes between motion segments. Deletion removes a car from
the participating set. Creation selects an unused identifier and checks that the
new car fits safely between its neighbors. With several lanes, each lane has its own changing
set of cars, and deletion and creation happen lane by lane. (see Models 3 and 4)
-/

/--
The relation `F(n) << n` from paper. Car `n` is safely ahead of its follower.
-/
@[reducible]
def Car.IsAheadItsFollower (n : Car) (cars : Finset Car) (b B : ℝ)
    (x v : Car → ℝ) : Prop :=
  ∀ j ∈ cars, n.IsLeaderOf j cars x → j.IsBehind n b B x v

def new (cars : Finset Car) : SetM (Car × Finset Car) := do
  let n ← chooseFrom {n | n ∉ cars}
  return (n, insert n cars)

def delete (cars : Finset Car) : SetM (Finset Car) := do
  let n ← chooseFrom {n | n ∈ cars}
  return cars.erase n

/--
Create new cars and check their conformance.
-/
def create (cars : Finset Car) (b B : ℝ) (x v : Car → ℝ) := do
  let (n, cars_new) ← new cars
  unless (0 ≤ v n ∧ ∀ j ∈ cars, x n ≠ x j) do abort
  unless (n.IsAheadItsFollower cars_new b B x v) do abort -- F(n) << n
  unless (n.IsBehindItsLeader cars_new b B x v) do abort -- n << L(n)
  return cars_new

/--
Lanes are indexed by natural numbers; `Lane → Finset Car` records their cars.
-/
abbrev Lane := ℕ

/--
Lane-wise deletion, corresponding to `∀ l : L, delete_l∗` from paper.
-/
def delete_l (lanes : Finset Lane) (cars : Lane → Finset Car) :
    SetM (Lane → Finset Car) := do
  let mut cars := cars
  for l in lanes.toList do
    let j ← choose ℕ
    for _ in [:j] do -- delete j cars from lane l
      let laneCars ← delete (cars l)
      cars := Function.update cars l laneCars
  return cars

/--
Lane-wise creation, corresponding to `∀ l : L, new_l∗` from paper.
-/
def create_l (lanes : Finset Lane) (cars : Lane → Finset Car)
    (b B : ℝ) (x v : Car → ℝ) : SetM (Lane → Finset Car) := do
  let mut cars := cars
  for l in lanes.toList do
    let j ← choose ℕ
    for _ in [:j] do -- create j cars in lane l
      let laneCars ← create (cars l) b B x v
      cars := Function.update cars l laneCars
  return cars

end FM11
