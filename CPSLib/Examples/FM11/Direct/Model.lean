import CPSLib.Examples.FM11.Defs
import CPSLib.Core.QODE

/-!
# Highway Car Control Case Study (FM11): the paper's models as programs

The paper's four models, transcribed directly: each controller is one hybrid program that
repeats the control choices of all cars followed by their motion (`dyn`). Safe following and the
population changes are those of `CPSLib.Examples.FM11.Defs`; the motion is FM11's differential
equation, written below.
-/

noncomputable section

open CPSLib

namespace FM11.Direct

/-!
## Continuous motion between control updates

For participating cars, motion follows `x' = v`, `v' = a`, and `a' = 0`.
Acceleration is therefore constant during each continuous segment.
The evolution domain prevents negative velocities and limits each segment to at
most `ε` time units.
-/

/--
Type of `x : Car → ℝ`, `v : Car → ℝ` and `a : Car → ℝ`.
-/
abbrev xva := (Car → ℝ) × (Car → ℝ) × (Car → ℝ)

/--
Quantified ODE for car motion.
-/
@[simp] def motion (cars : Finset Car) : Set Car × (xva → xva) :=
  (cars, fun (_x, v, a) => (v, a, 0))

/--
ODE modelling time.
-/
@[simp] def time : ℝ → ℝ := fun _t => 1

/--
Evolution domain: velocities remain nonnegative and elapsed time is at most `ε`.
-/
@[simp] def domain (ε : ℝ) (cars : Finset Car) : xva × ℝ → Prop
  | ((_x, v, _a), t) => (∀ i ∈ cars, 0 ≤ v i) ∧ t ≤ ε

/--
Evolve the cars simultaneously with a clock starting at zero.
-/
def dyn (ε : ℝ) (cars : Finset Car) (x v a : Car → ℝ) := do
  let ((x, v, a), _t) ← evolve (motion cars, time)
                               (domain ε cars)
                               ((x, v, a), 0)
  return (x, v, a)

/-!
## The controllers of local lane control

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

/-!
## Model 1: local lane control

The leader chooses with `l_ctrl`, then the follower with `f_ctrl`, and both cars move.
-/

structure LaneResult where
  x : Car → ℝ
  v : Car → ℝ

/--
Local lane control with two cars: `f` (follower) and `l` (leader).
-/
def llc (A b B ε : ℝ) (f l : Car) (x v a : Car → ℝ) : SetM LaneResult := do
  let mut (x, v, a) := (x, v, a)
  let n ← choose ℕ
  for _ in [:n] do
    a ← l_ctrl A B l a
    a ← f_ctrl A b B ε f l x v a
    (x, v, a) ← dyn ε {f, l} x v a
  return { x, v }

/-!
## Model 2: global lane control

For a fixed lane population, every car applies the follower controller relative
to its own leader. All controllers read the same initial state, and their acceleration
choices are collected before the cars move together.
-/

/--
Generalized `f_ctrl`: in the second option, `Safe_ε` must hold for `L(i)`.
This is not equivalent to:
`let l ← chooseS {l | l.IsLeaderOf i cars x} ; f_ctrl`
because that would require every car to have a leader and fail otherwise.
The frontmost car has no leader, so it must choose the first or third option.
-/
def ctrl_i (A b B ε : ℝ) (cars : Finset Car) (i : Car)
    (x v a : Car → ℝ) : SetM (Car → ℝ) :=
  (do
    let ai ← choose ℝ
    unless (-B ≤ ai ∧ ai ≤ -b) do abort
    return Function.update a i ai)
    <|>
  (do
    let l ← chooseFrom {l | l.IsLeaderOf i cars x} -- leader of car i
    unless Safe_ε A b B ε x v i l do abort
    let ai ← choose ℝ
    unless (-B ≤ ai ∧ ai ≤ A) do abort
    return Function.update a i ai)
    <|>
  (do
    unless v i = 0 do abort
    return Function.update a i 0)

/--
Run the controllers for all cars simultaneously: each reads the same initial
state. Each `ctrl_i` only updates `a(i)`, so a sequential loop collecting those
updates preserves the simultaneous control semantics.
-/
def ctrl_n (A b B ε : ℝ) (cars : Finset Car)
    (x v a : Car → ℝ) : SetM (Car → ℝ) := do
  let mut a_res := a
  for i in cars.toList do
    let ai ← ctrl_i A b B ε cars i x v a
    a_res := Function.update a_res i (ai i)
  return a_res

-- def ctrl_n (A b B ε : ℝ) (cars : Finset Car)
--     (x v a : Car → ℝ) : SetM (Car → ℝ) := do
--   chooseS {a' | (∀ i ∈ cars, Function.update a i (a' i) ∈
--                   SetM.run (ctrl_i A b B ε cars i x v a)) ∧
--                   ∀ i, i ∉ cars → a' i = a i}

/--
Global lane control with a fixed set of cars.
-/
def glc (A b B ε : ℝ) (cars : Finset Car) (x v a : Car → ℝ) : SetM LaneResult := do
  let mut (x, v, a) := (x, v, a)
  let n ← choose ℕ
  for _ in [:n] do
    a ← ctrl_n A b B ε cars x v a
    (x, v, a) ← dyn ε cars x v a
  return { x, v }

/-!
## Model 3: local highway control

The population can now change between motion segments. Deletion removes a car from
the participating set. Creation selects an unused identifier and checks that the
new car fits safely between its neighbors.
-/

structure LhcResult extends LaneResult where
  cars : Finset Car

/--
Local highway control with a dynamic set of cars.
-/
def lhc (A b B ε : ℝ) (cars : Finset Car) (x v a : Car → ℝ) : SetM LhcResult := do
  let mut (x, v, a) := (x, v, a)
  let mut cars := cars
  let i ← choose ℕ
  for _ in [:i] do -- run i iterations
    let j ← choose ℕ
    for _ in [:j] do -- delete j cars
      cars ← delete cars
    let j' ← choose ℕ
    for _ in [:j'] do -- create j' cars
      cars ← create cars b B x v
    a ← ctrl_n A b B ε cars x v a
    (x, v, a) ← dyn ε cars x v a
  return { cars, x, v }

/-!
## Model 4: global highway control

Each lane has its own changing set of cars, while positions, velocities, and
accelerations are shared across lanes. Unlike the preceding models, GHC is not
given as an explicit program in the paper; the program below assembles its
lane-wise operations.

A car may occupy multiple lanes. Its single acceleration choice must be allowed
by every lane controller in which it participates. After the lane-wise population
changes and control choices, all cars in the selected lanes evolve together.
-/

structure GhcResult extends LaneResult where
  cars : Lane → Finset Car

/--
Lane-wise global control, corresponding to `∀ l : L, ctrl_n_l` from paper.
A car occupying multiple lanes must choose one acceleration
allowed by each of its lane controllers, all reading the same initial state.
-/
def ctrl_n_l (A b B ε : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car)
    (x v a : Car → ℝ) : SetM (Car → ℝ) := do
  let mut a_res := a
  for i in (lanes.biUnion cars).toList do -- all cars in the selected lanes
    let ai ← choose ℝ -- choose a(i) once, including when car i occupies multiple lanes
    for l in lanes.toList do
      if i ∈ cars l then -- lanes containing car i
        let a_new := Function.update a i ai
        -- Check that ai is allowed by the controller for lane l.
        ensure (a_new ∈ SetM.run (ctrl_i A b B ε (cars l) i x v a))
    a_res := Function.update a_res i ai
  return a_res

/--
Global highway control with a dynamic set of cars across multiple lanes.
-/
def ghc (A b B ε : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car)
    (x v a : Car → ℝ) : SetM GhcResult := do
  let mut (x, v, a) := (x, v, a)
  let mut cars := cars
  let n ← choose ℕ
  for _ in [:n] do
    cars ← delete_l lanes cars
    cars ← create_l lanes cars b B x v
    a ← ctrl_n_l A b B ε lanes cars x v a
    (x, v, a) ← dyn ε (lanes.biUnion cars) x v a
  return { cars, x, v }

end FM11.Direct
