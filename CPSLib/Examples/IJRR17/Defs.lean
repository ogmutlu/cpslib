import CPSLib.Core.ODE
import CPSLib.Tactic.DeriveState
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Ground-Robot Obstacle Avoidance and Navigation (IJRR17): shared definitions

A ground robot moves among obstacles along circular paths. It repeatedly chooses whether to
brake, remain stopped, or follow a new path, then moves continuously until its next control
step. The models identify conditions under which these choices avoid collisions, given bounds on
acceleration, braking, obstacle speed, and the time between control steps. For moving obstacles,
passive safety requires the robot to be stopped whenever a collision occurs.

The case study begins with a parametric robot controller and a model for static obstacles, then
progressively extends it to moving obstacles, limited visibility, sensing and actuator
uncertainty, and asynchronous control. The final models address navigation: reaching a waypoint
and crossing an intersection.

This file holds what both formulations of the case study use: the plane and the robot, the
clearance margins of the controllers, the sensors, the environment of the tracked obstacles, the
ODEs and evolution domains of the motion, the tests of the intersection controller, the refined
obstacle of Model 5, and the assumptions on the constants. The models are written twice:
- `Direct/`: the paper's Models 1 to 14, transcribed as programs.
- `Structured/`: the same models as simple time-triggered models of `CPSLib.Stdlib.Models`.

The models follow the authors' KeYmaera X archive `robix.kyx` (in `keymaera/IJRR17/`) where it
differs from the printed equations. The differences are listed in `DEVIATIONS.md`.
-/

noncomputable section

open CPSLib

namespace IJRR17

/-! ## The plane and the robot -/

abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/--
Rotate a planar direction counterclockwise by a right angle: the `d⊥` of the paper.
-/
@[simp] def perp (dir : Vec2) : Vec2 := !₂[-dir 1, dir 0]

/--
The maximum absolute coordinate, used to express conservative clearance guards: the
paper's `‖p - o‖∞`. It underestimates the Euclidean distance by a factor of at most `√2`.
-/
def infNorm (pos : Vec2) : ℝ := max |pos 0| |pos 1|

/--
The robot's physical state.
- `pos`, `dir`: position and direction in the plane.
- `speed`: speed along `dir`.
- `ω`: angular velocity, `ω > 0` means turning left (counterclockwise).
-/
structure Robot where
  pos : Vec2
  dir : Vec2
  speed : ℝ
  ω : ℝ
  deriving ODEState

/-- An obstacle's identity, for the tracked obstacles of Model 12. -/
abbrev Obstacle := ℕ

/-- A clock: `t' = 1`. -/
@[simp] def timeODE : ℝ → ℝ := fun _t => 1

/-! ## Clearance margins

The distances a controller reserves before it accelerates on a new path. -/

/--
Distance traveled while braking from `speed` with constant braking magnitude `b`.
-/
noncomputable def stopDist (b speed : ℝ) : ℝ := speed ^ 2 / (2 * b)

/--
Clearance reserved for the robot to accelerate at `A` for up to `ε` time units,
then brake with magnitude `b`, while an obstacle approaches at speed `Vobs`.
Setting `Vobs = 0` gives the static-obstacle margin. (see Eqs. (7), (23))
-/
noncomputable def stoppingMargin (A b Vobs ε speed : ℝ) : ℝ :=
  stopDist b speed + Vobs * speed / b + (A / b + 1) * (A / 2 * ε ^ 2 + ε * (speed + Vobs))

/--
Distance reserved for an obstacle traveling at speed `Vobs` to react for `τ` time
units and then brake with magnitude `bObs`. (see Model 4)
-/
noncomputable def friendlyMargin (bObs τ Vobs : ℝ) : ℝ := Vobs ^ 2 / (2 * bObs) + τ * Vobs

/--
Clearance required for the chosen acceleration `a`. If speed stays nonnegative
through `ε`, use the usual reaction-and-braking margin. Otherwise use the distance
until the robot stops, including obstacle travel during that time. (see Eqs. (42)--(44))
-/
noncomputable def actualMargin (b Vobs ε speed a : ℝ) : ℝ :=
  if 0 ≤ speed + a * ε
  then stoppingMargin a b Vobs ε speed
  else -(speed ^ 2) / (2 * a) - Vobs * speed / a

/-! ## Sensors -/

/--
Choose a measured position within Euclidean distance `Δp` of the actual position.
Speed is measured exactly. (see Model 8, Eq. (46))
-/
def locate (Δp : ℝ) (pos : Vec2) (speed : ℝ) : SetM (Vec2 × ℝ) := do
  let posMeasured ← chooseFrom {p : Vec2 | ‖p - pos‖ ≤ Δp}
  return (posMeasured, speed)

/--
Choose a nonnegative speed measurement within `Δs` of the actual speed.
Return the unchanged position and the conservative speed estimate `speedMeas + Δs`.
(see Model 10, Eq. (52))
-/
def sense (Δs : ℝ) (pos : Vec2) (speed : ℝ) : SetM (Vec2 × ℝ) := do
  let speedMeasured ← chooseFrom {s : ℝ | 0 ≤ s ∧ speed - Δs ≤ s ∧ s ≤ speed + Δs}
  return (pos, speedMeasured + Δs)

/-! ## Tracked obstacles -/

/--
Choose a finite sequence of velocity updates for the tracked obstacles `obsIds`, each of speed
at most its bound `Vobs i`. Positions and unselected velocities stay fixed. (see Model 12,
Eq. (56))
-/
def ctrl_obstacles
    (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ) (vObs : Obstacle → Vec2) := do
  let mut vObs := vObs
  let n ← choose ℕ
  for _ in [:n] do
    let i ← chooseFrom obsIds
    let vObsNew ← chooseFrom {vObs : Vec2 | ‖vObs‖ ≤ Vobs i}
    vObs := Function.update vObs i vObsNew
  return vObs

/-! ## Motion

The dynamics of the robot and of the obstacles, and the evolution domains of the programs. The
flows of both formulations are these ODEs. -/

/--
Robot motion with constant acceleration `a` and curve radius `r`.
The heading rotates at angular velocity `ω`, which changes at rate `a / r`.
-/
noncomputable def robotMotionODE (a r : ℝ) : Vec2 × Vec2 × ℝ × ℝ → Vec2 × Vec2 × ℝ × ℝ
  | (_pos, dir, speed, ω) => (speed • dir, ω • perp dir, a, a / r)

/--
Joint motion of the robot and an obstacle with constant velocity `vObs`. (see Eq. (24))
-/
noncomputable def motionODE (a r : ℝ) (vObs : Vec2)
  | (pos, dir, speed, ω, (_posObs : Vec2)) =>
    let (pos', dir', speed', ω') := robotMotionODE a r (pos, dir, speed, ω)
    (pos', dir', speed', ω', vObs)

/--
Continuous motion lasts at most `ε` time units after a clock reset and keeps
robot speed nonnegative. It may stop at any earlier time.
-/
def domain (ε : ℝ) : (Vec2 × Vec2 × ℝ × ℝ × Vec2) × ℝ → Prop
  | ((_pos, _dir, speed, _ω, _posObs), t) => t ≤ ε ∧ 0 ≤ speed

/--
Joint motion with an additional angular-progress variable: `β` changes at rate `ω`.
The remaining components evolve as in `motionODE`.
-/
noncomputable def orientationODE (a r : ℝ) (vObs : Vec2)
  | ((_pos : Vec2), dir, (_posObs : Vec2), (speed : ℝ), (ω : ℝ), (_β : ℝ)) =>
    (speed • dir, ω • perp dir, vObs, a, a / r, ω)

/--
Motion keeps robot speed nonnegative and the local clock at most `ε`.
-/
def orientationDomain (ε : ℝ) : (Vec2 × Vec2 × Vec2 × ℝ × ℝ × ℝ) × ℝ → Prop :=
  fun ((_pos, _dir, _posObs, speed, _ω, _β), t) => t ≤ ε ∧ 0 ≤ speed

/--
QODE describing the obstacle motion.
-/
def obstaclesQODE (obsIds : Set Obstacle) (vObs : Obstacle → Vec2) :
    Set Obstacle × ((Obstacle → Vec2) → (Obstacle → Vec2)) :=
  (obsIds, fun _posObs => vObs)

/--
The shared clock stays at most `ε` and robot speed remains nonnegative.
-/
def nobsDomain (ε : ℝ) :
    (Vec2 × Vec2 × ℝ × ℝ) × (Obstacle → Vec2) × ℝ → Prop :=
  fun ((_pos, _dir, speed, _ω), _posObs, t) => 0 ≤ speed ∧ t ≤ ε

/--
Straight-line motion: position changes at speed `speed`, and speed at acceleration `a`.
-/
def lineMotion (a : ℝ) : ℝ × ℝ → ℝ × ℝ := fun (_pos, speed) => (speed, a)

/--
Straight-line motion keeps speed nonnegative and lasts at most `ε` time units.
-/
def lineDomain (ε : ℝ) : (ℝ × ℝ) × ℝ → Prop :=
  fun ((_pos, speed), t) => t ≤ ε ∧ 0 ≤ speed

/--
Straight-line robot and obstacle motion, with constant accelerations `a` and `aObs`.
Each position changes at its corresponding speed.
-/
def intersectionMotion (a aObs : ℝ) : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ :=
  fun (_pos, speed, _posObs, vObs) => (speed, a, vObs, aObs)

/--
Motion keeps robot speed nonnegative, obstacle speed at least `Vmin`, and the
local clock at most `ε`.
-/
def intersectionDomain (ε Vmin : ℝ) : (ℝ × ℝ × ℝ × ℝ) × ℝ → Prop :=
  fun ((_pos, speed, _posObs, vObs), t) => t ≤ ε ∧ 0 ≤ speed ∧ Vmin ≤ vObs

/-! ## Crossing an intersection

The tests of the intersection controller (Model 14). Both paths place the intersection at
coordinate zero. -/

/--
Holds when either the robot or the obstacle has already passed the intersection.
-/
@[reducible]
def AfterX (pos posObs : ℝ) : Prop := 0 < pos ∨ 0 < posObs

/--
Holds when the robot is moving and the crossing test permits acceleration.
The alternatives compare obstacle position at the robot's coasting arrival time
or use the obstacle's minimum speed and the robot's increased speed.
-/
@[reducible]
def PassFaster (A Vmin ε pos speed posObs vObs : ℝ) : Prop :=
  0 < speed ∧ (posObs + vObs * (-pos / speed) + A / 2 * (-pos / speed) ^ 2 < 0 ∨
    0 < posObs + Vmin * (-pos) / (speed + A * ε))

/--
Holds when the robot is moving and, using the obstacle's minimum speed, the obstacle
will have passed the intersection by the robot's coasting arrival time.
-/
@[reducible]
def PassCoast (Vmin pos speed posObs : ℝ) : Prop :=
  0 < speed ∧ 0 < posObs + Vmin * (-pos) / speed

/-!
## Model 5: Refined Obstacle Motion

To express the obstacle's ability to stop, the obstacle's motion is described separately while
the robot stays fixed. The obstacle follows a fixed direction and chooses an acceleration at each
step, with braking magnitude at most `bObs`. Each physical phase lasts at most `ε`. The model
occurs only in the statement of passive-friendly safety (Model 4), in both formulations.
(see Section 6.3, Model 5, and archive Theorem 3)
-/

/--
An obstacle moves in the fixed direction `dirObs`, with speed `speedObs`
and constant acceleration `aObs` during each physical phase.
-/
def obstacleODE (dirObs : Vec2) (aObs : ℝ) : Vec2 × ℝ → Vec2 × ℝ :=
  fun (_posObs, speedObs) => (speedObs • dirObs, aObs)

/--
The obstacle keeps nonnegative speed and evolves for at most `ε` time units.
-/
def obstacleDomain (ε : ℝ) : (Vec2 × ℝ) × ℝ → Prop :=
  fun ((_posObs, speedObs), t) => 0 ≤ speedObs ∧ t ≤ ε

/--
Repeated obstacle acceleration choices and motion along a fixed direction.
Each choice is at least `-bObs` and satisfies `speedObs + aObs * ε ≤ Vobs`.
Motion may end before `ε`; any finite number of control steps, including zero, is
permitted.
-/
def obstacleProg (bObs Vobs ε : ℝ) (dirObs posObs : Vec2) (speedObs : ℝ) := do
  let mut (posObs, speedObs) := (posObs, speedObs)
  let n ← choose ℕ
  for _ in [:n] do
    let aObs ← chooseFrom {a : ℝ | -bObs ≤ a ∧ speedObs + a * ε ≤ Vobs}
    ((posObs, speedObs), _) ← evolve (obstacleODE dirObs aObs, timeODE)
                                     (obstacleDomain ε) ((posObs, speedObs), 0)
  return (posObs, speedObs)

/-! ## Assumptions -/

/-- The robot's heading is a unit vector. -/
@[reducible]
def UnitDirection (dir : Vec2) : Prop := ‖dir‖ = 1

/-- Bounds shared by archive Theorems 1--9. `Ω` only bounds steering choices. -/
@[reducible]
def Bounds (A b Vobs ε : ℝ) : Prop := 0 ≤ A ∧ 0 < b ∧ 0 ≤ Vobs ∧ 0 < ε

/-- The parameter conditions of archive Theorem 11. -/
@[reducible]
def WaypointBounds (A b ε Δg Vg : ℝ) : Prop :=
  0 < A ∧ 0 < b ∧ 0 < ε ∧ 2 * A * ε ≤ Vg ∧ Vg * ε + stopDist b Vg < Δg

end IJRR17
