import CPSLib.Examples.FM11.Defs
import CPSLib.Stdlib.Models
import CPSLib.Tactic.ShowHP

/-!
# Highway Car Control Case Study (FM11): the paper's models as hybrid models

FM11's four models as time-triggered models of `CPSLib.Stdlib.Models`, the same four as the
programs of `Direct/Model.lean`. Safe following and the population changes are those of
`CPSLib.Examples.FM11.Defs`; the motion is the plant of each model, FM11's `x' = v`, `v' = a`. In
every model the acceleration is the command, so it stays fixed during a flow, as FM11's `a' = 0`
keeps it; the cars move inside FM11's evolution domain, forward; and the period is FM11's `ε`.

- Model 1, local lane control, `llc`: a follower `f` behind a leader `l`. There is no context, so
  `K` is `Unit`. The controller is FM11's: `l_ctrl` and then `f_ctrl`.
  `Extra/llcEquivalence.lean` shows that its runs give exactly the outputs of FM11's program.
- Model 2, global lane control, `glc`: a fixed set of cars in one lane, each with FM11's controller
  of a car in a lane relative to its own leader (`laneController`).
- Model 3, local highway control, `lhc`: the cars of one lane are the context. Before each decision
  cars leave and enter the lane (`lhcUpdate`).
- Model 4, global highway control, `ghc`: several lanes; the context is the lane membership
  `Lane → Finset Car`. The environment deletes and admits cars lane by lane (`ghcUpdate`). Every
  active car chooses an acceleration that every lane it occupies allows (`ghcController`).

Each model needs two facts when it is defined: its controller always has an answer, because every
car may brake, and the environment may leave the population as it is, because it may delete and
admit no car. The default tactics of the models find both from the parameter facts, so this file
holds no proofs.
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
def carsPlant {K : Type} (active : K → Finset Car) : Plant K OdeSt Accel Qode where
  dynamics k a := ((active k : Set Car), fun (_x, v) => (v, a))
  domain k := fun (_x, v) => ∀ i ∈ active k, 0 ≤ v i

/-! ## Model 1: local lane control -/

/-!
### The controllers

The leader may choose any acceleration within its bounds. The follower has three
options: brake, use the `Safe_ε` margin to choose an acceleration within the wider
bounds, or keep zero acceleration when already stopped. (see Model 1)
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
def llcPlant (f l : Car) : Plant Unit OdeSt Accel Qode where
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

#show_hp (detail := .model) llc

/-! ## Model 2: global lane control -/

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

/-! ## Model 3: local highway control -/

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

/-! ## Model 4: global highway control -/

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
