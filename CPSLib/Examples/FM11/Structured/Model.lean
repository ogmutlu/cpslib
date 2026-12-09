import CPSLib.Examples.FM11.Defs
import CPSLib.Stdlib.Models
import CPSLib.Tactic.ShowHP

/-!
# Highway Car Control Case Study (FM11): the paper's models as hybrid models

Cars drive along a highway, one behind another in each lane, under adaptive cruise control. Each
car chooses its own acceleration from what it sees of the car ahead, and between two of its
decisions up to `ε` time passes. In that time the car ahead may brake as hard as it can. A car
must therefore choose so that it can still stop behind the car ahead, whatever that car does until
the next decision. No car may ever collide with the car ahead of it: not two cars alone, not a
whole lane, not when cars enter and leave a lane, and not when cars change lanes.

The case study FM11 builds this up in four models, each reusing the argument of the one before:
- Model 1, local lane control: a follower behind its leader.
- Model 2, global lane control: a fixed set of cars in one lane, each a follower of the car ahead.
- Model 3, local highway control: cars enter and leave the lane.
- Model 4, global highway control: several lanes, and cars that occupy two lanes while they change
  lanes.

This file writes the four models as simple time-triggered models of `CPSLib.Stdlib.Models`, the
same four as the programs of `Direct/Model.lean`, and explains each idea where its model uses it.
Safe following, lane safety, the response-time test `Safe_ε` and the population changes are in
`CPSLib.Examples.FM11.Defs`, to be consulted for their definitions.

How the models write the paper's programs:
- The motion is the plant of each model, FM11's `x' = v`, `v' = a`. The acceleration is the
  command, so it stays fixed during a flow, as FM11's `a' = 0` keeps it. The cars move inside
  FM11's evolution domain, forward, for at most the period `ε`.
- Model 1 has no context, so `K` is `Unit`. `Extra/llcEquivalence.lean` shows that its runs give
  exactly the outputs of FM11's program.
- In Models 3 and 4 the cars of the lanes are the context: the environment deletes and admits cars
  before each decision (`lhcUpdate`, `ghcUpdate`).
- Each model needs two facts when it is defined: its controller always has an answer, because
  every car may brake, and the environment may leave the population as it is, because it may
  delete and admit no car. The default tactics of the models find both from the parameter facts,
  so this file holds no proofs.
-/

noncomputable section

open CPSLib Std.WP

namespace FM11.Structured

abbrev Pos := (Car → ℝ) -- x
abbrev Vel := (Car → ℝ) -- v
abbrev OdeSt := Pos × Vel
abbrev Accel := Car → ℝ
abbrev Qode := Set Car × (OdeSt → OdeSt)

/-- FM11's `motion` of the cars `active k`: `x' = v`, `v' = a`, inside FM11's evolution domain:
they drive forward. The other cars do not move. -/
def carsPlant {K : Type} (active : K → Finset Car) : Plant OdeSt Accel K Qode where
  dynamics k a := ((active k : Set Car), fun (_x, v) => (v, a))
  domain k := fun (_x, v) => ∀ i ∈ active k, 0 ≤ v i

/-!
## Model 1: Local Lane Control

Two cars drive in one lane: a follower `f` behind a leader `l`. Their positions, velocities and
accelerations are `x`, `v` and `a`. A car accelerates by at most `A`, and brakes by at least `b`
and at most `B`, where `0 ≤ A` and `0 < b ≤ B`.

Being behind is not enough for safe following: the follower must also be able to stop in time.
Braking by `b`, the follower stops after `v f ² / (2b)`; braking by `B`, the leader stops after
`v l ² / (2B)`. The follower follows safely (`Car.IsBehind`, FM11's `f << l`) if it is behind the
leader, both drive forward, and the follower's stopping point lies before the leader's. Then the
follower can always brake and stop behind the leader, however hard the leader brakes.

The leader may choose any acceleration within its bounds. The follower has three options: brake,
stay stopped if it is stopped, or accelerate by up to `A`. It may accelerate only if it passes the
response-time test `Safe_ε`: after accelerating by `A` for the whole period `ε` and then braking
by `b`, its stopping point still lies before the leader's. (see Section 5)
-/

/--
Update the leader's acceleration `a(l)` within `[-B, A]`.
-/
def l_ctrl (A B : ℝ) (l : Car) (a : Car → ℝ) : SetM (Car → ℝ) := do
  let al ← choose ℝ
  unless (-B ≤ al ∧ al ≤ A) do abort
  return Function.update a l al

/--
Update the follower's acceleration `a(f)`: brake, choose a safe acceleration,
or remain stopped.
-/
def f_ctrl (A b B ε : ℝ) (f l : Car) (x v a : Car → ℝ) : SetM (Car → ℝ) :=
  (do
    let af ← choose ℝ
    unless (-B ≤ af ∧ af ≤ -b) do abort
    return Function.update a f af)
    <|>
  (do
    unless Safe_ε A b B ε x v f l do abort
    let af ← choose ℝ
    unless (-B ≤ af ∧ af ≤ A) do abort
    return Function.update a f af)
    <|>
  (do
    unless v f = 0 do abort
    return Function.update a f 0)

/-- FM11's `motion {f, l}`: `x' = v`, `v' = a` for the follower and the leader, inside FM11's
evolution domain: both cars drive forward. -/
def llcPlant (f l : Car) : Plant OdeSt Accel (D := Qode) where
  dynamics _ a := ({f, l}, fun (_, v) => (v, a))
  domain _ := fun (_, v) => 0 ≤ v f ∧ 0 ≤ v l

/-- FM11's local lane control (Model 1): in every cycle the leader picks an acceleration in
`[-B, A]` (`l_ctrl`), then the follower brakes, accelerates behind `Safe_ε`, or stays stopped
(`f_ctrl`), and the cars move for at most `ε`. The parameter facts are arguments, so the model
exists only for valid parameters: with them both cars may always brake. -/
def llc (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) (f l : Car) :
    SimpleTimeTriggeredModel (llcPlant f l) where
  period := ε
  controller _ a := fun (x, v) _ => do
    let a ← l_ctrl A B l a
    f_ctrl A b B ε f l x v a

#show_hp llc

/-!
## Model 2: Global Lane Control

A fixed set of cars `cars` drives in one lane. The leader of a car is the next car ahead
(`Car.IsLeaderOf`, FM11's `L(i)`). The frontmost car has none, so the relation is not a function.

Every car runs Model 1's controller, as the follower of its own leader, and all cars decide at
the same time. The lane is safe (`LaneSafe`) if every car drives forward, no two cars are at the
same place, and every car follows its leader safely. Safe following is transitive for cars in
lane order. So in a safe lane every car follows safely all the cars ahead of it as well, in
particular all its successive leaders (`Car.IsBehindLStar`, FM11's `i << L*(i)`), which is how
FM11 states lane safety. (see Section 6)
-/

/-- FM11's controller of car `i` in a lane (`ctrl_i`): brake, accelerate behind a leader that passes
`guard`, or stay stopped. The guard of FM11 is the response-time test `Safe_ε`; a car without a
leader can only brake or stay stopped. -/
def ctrlCar (A b B : ℝ) (guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop)
    (cars : Finset Car) (i : Car) (x v : Car → ℝ) : SetM ℝ :=
  (do
    let ai ← choose ℝ
    ensure (-B ≤ ai ∧ ai ≤ -b)
    return ai)
    <|>
  (do
    let l ← chooseFrom {l | l.IsLeaderOf i cars x}
    ensure (guard x v i l)
    let ai ← choose ℝ
    ensure (-B ≤ ai ∧ ai ≤ A)
    return ai)
    <|>
  (do
    ensure (v i = 0)
    return 0)

/-- FM11's controller of a lane (`ctrl_n`): every car of the lane chooses with `ctrlCar` relative
to its own leader, all from the same state, and every other car gets `0`. -/
def laneController (A b B ε : ℝ) (cars : Finset Car) (x v : Car → ℝ) : SetM Accel := do
  let mut a : Accel := fun _ => 0
  for i in cars.toList do
    let ai ← ctrlCar A b B (Safe_ε A b B ε) cars i x v
    a := Function.update a i ai
  return a

/-- FM11's global lane control (Model 2): a fixed set of cars in one lane, all deciding in every
cycle, and the cars move for at most `ε`. -/
def glc (A b B : ℝ) (ε : PosReal) (hbB : b ≤ B) (cars : Finset Car) :
    SimpleTimeTriggeredModel (carsPlant fun _ : Unit => cars) where
  period := ε
  controller _ _ := fun (x, v) _ => laneController A b B ε cars x v

#show_hp glc

/-!
## Model 3: Local Highway Control

Cars now leave and enter the lane between two decisions. A car may leave at any time (`delete`).
A new car (`create`) takes an unused identifier, and it may enter only if it fits safely: it
drives forward, takes a free position, follows its leader safely, and its follower follows it
safely. Removing a car leaves its follower behind a car further ahead, which it follows safely
too, so both changes keep the lane safe. (see Section 7)
-/

/-- The environment of a lane: cars leave (`delete`), then cars enter (`create`), each any number
of times. -/
def lhcUpdate (b B : ℝ) (cars : Finset Car) (x v : Car → ℝ) : SetM (Finset Car) := do
  let mut cars := cars
  let j ← choose ℕ
  for _ in [:j] do
    cars ← delete cars
  let j' ← choose ℕ
  for _ in [:j'] do
    cars ← create cars b B x v
  return cars

/-- FM11's local highway control (Model 3): the cars of the lane are the context. Before each
decision cars leave and enter; then every car decides, and the cars move for at most `ε`. -/
def lhc (A b B : ℝ) (ε : PosReal) (hbB : b ≤ B) :
    SimpleTimeTriggeredModel (carsPlant fun cars : Finset Car => cars) where
  period := ε
  environment cars := fun (x, v) => lhcUpdate b B cars x v
  controller cars _ := fun (x, v) _ => laneController A b B ε cars x v

#show_hp lhc

/-!
## Model 4: Global Highway Control

The highway has several lanes, each with its own changing set of cars, `Lane → Finset Car`. Cars
leave and enter lane by lane (`delete_l`, `create_l`). A car that changes lanes is in both lanes
for a while: it must then follow safely in both, so it chooses one acceleration that the
controllers of both lanes allow. Every lane is a lane of Model 3, so the highway is safe if every
lane is. (see Section 8)
-/

/-- The environment of the highway: lane by lane, cars leave (`delete_l`), then cars enter
(`create_l`). -/
def ghcUpdate (b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car)
    (x v : Car → ℝ) : SetM (Lane → Finset Car) := do
  let cars ← delete_l lanes cars
  create_l lanes cars b B x v

/-- FM11's controller of the highway (`∀ l, ctrl_n_l`): each active car chooses one acceleration
that the controller of every lane it occupies allows, and every other car gets `0`. -/
def ghcController (A b B : ℝ) (lanes : Finset Lane)
    (guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop)
    (cars : Lane → Finset Car) (x v : Car → ℝ) : SetM Accel := do
  let mut a_res : Accel := fun _ => 0
  for i in (lanes.biUnion cars).toList do
    let ai ← choose ℝ
    for l in lanes.toList do
      if i ∈ cars l then
        ensure (ai ∈ SetM.run (ctrlCar A b B guard (cars l) i x v))
    a_res := Function.update a_res i ai
  return a_res

/-- FM11's global highway control (Model 4): the lane membership is the context. Before each
decision cars leave and enter lane by lane; then every active car decides, and the cars of all
lanes move for at most `ε`. -/
def ghc (A b B : ℝ) (ε : PosReal) (hbB : b ≤ B) (lanes : Finset Lane) :
    SimpleTimeTriggeredModel (carsPlant fun cars : Lane → Finset Car => lanes.biUnion cars) where
  period := ε
  environment cars := fun (x, v) => ghcUpdate b B lanes cars x v
  controller cars _ := fun (x, v) _ => ghcController A b B lanes (Safe_ε A b B ε) cars x v

#show_hp ghc

end FM11.Structured
