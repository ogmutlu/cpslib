import CPSLib.Core.QODE
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# IJRR17 Case Study: Ground-Robot Obstacle Avoidance and Navigation

We consider a ground robot that moves among obstacles along circular paths.
The robot repeatedly chooses whether to brake, remain stopped, or follow a new path,
then moves continuously until its next control step. The models identify conditions
under which these choices avoid collisions, given bounds on acceleration, braking,
obstacle speed, and the time between control steps. For moving obstacles, passive
safety requires the robot to be stopped whenever a collision occurs.

The case study begins with a parametric robot controller and a model for static
obstacles, then progressively extends it to moving obstacles, limited visibility,
sensing and actuator uncertainty, and asynchronous control.
The final models address navigation: reaching a waypoint and crossing an intersection.

The models follow the authors' KeYmaera X archive `robix.kyx` (in `keymaera/IJRR17/`)
where it differs from the printed equations. The differences are listed in `DEVIATIONS.md`.

Let us start with some definitions that will be useful for the robot models.
-/

noncomputable section

open CPSLib

namespace IJRR17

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

/-!
## Model 1: Parametric Robot Controller

The controller chooses between braking, remaining stopped, and taking a new circular
path. It may brake at any time. It may remain stopped only when its speed is zero,
and it may take a new path only when the supplied safety condition holds.

The model has two parameters that later models will specify: `drive` chooses the
acceleration, and `Safe` checks whether that choice leaves enough room to avoid an
obstacle. The robot steers by choosing a radius instead of tracking the circle's
center.

The model chooses an obstacle point nondeterministically instead of modeling the
nearest-obstacle search. Safety must hold for every choice, including the closest
boundary point of the nearest obstacle.
(see Section 6.1.1, Model 1)
-/

/--
Choose between braking, remaining stopped, and following a new circular path.
A new path must satisfy the curve relation and pass the safety test.
Returns the chosen acceleration, angular velocity, radius, and obstacle point.
(see Model 1, Eqs. (1)--(5))

- `b`: braking magnitude; the braking branch chooses acceleration `-b`.
- `Ω`: bound on the absolute value of the angular velocity chosen for a new path.
- `posMeas`: robot position reported by the sensor, used by the safety test.
- `speedMeas`: robot speed reported by the sensor, used by the safety test.
- `posObs`: current chosen obstacle point, represents the relevant part of an obstacle.
- `ω`: current angular velocity, `ω > 0` means turning left (counterclockwise)
- `r`: current signed curve radius.
-/
def ctrl_robot (b Ω : ℝ) (drive : SetM ℝ) (Safe : Vec2 → Vec2 → ℝ → ℝ → Prop)
    (posMeas posObs : Vec2) (speed speedMeas ω r : ℝ) :=
  -- Brake on the current path.
  (do
    let a := -b
    return (a, ω, r, posObs))
    <|>
  -- Remain stopped, without turning.
  (do
    unless (speed = 0) do abort
    let a := 0
    let ω := 0
    return (a, ω, r, posObs))
    <|>
  -- Choose acceleration and a new path that pass the supplied safety test.
  (do
    let a ← drive
    let ω ← chooseFrom {ω : ℝ | -Ω ≤ ω ∧ ω ≤ Ω}
    let r ← chooseFrom {r : ℝ | r ≠ 0 ∧ r * ω = speed}
    let posObs ← choose Vec2
    ensure (Safe posMeas posObs speedMeas a)
    return (a, ω, r, posObs))

/-!
## Model 2: Static Safety with Maximum Acceleration

The robot now checks its path against stationary obstacles. Before accelerating at
`A` for up to `ε` time units, it reserves enough distance to brake with magnitude
`b` afterward. The same motion and control loop will be reused for moving obstacles
and uncertain measurements by changing the obstacle control, safety guard, sensing,
and actuation. (see Section 6.1)
-/

/--
The state returned after robot and obstacle motion.
- `robot`: the robot's position, direction, speed, and angular velocity.
- `posObs`, `vObs`: selected obstacle position and velocity.
- `r`: signed curve radius.
-/
structure Result where
  robot : Robot
  posObs : Vec2
  vObs : Vec2
  r : ℝ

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

@[simp] def timeODE : ℝ → ℝ := fun _t => 1

/--
Continuous motion lasts at most `ε` time units after a clock reset and keeps
robot speed nonnegative. It may stop at any earlier time.
-/
def domain (ε : ℝ) : (Vec2 × Vec2 × ℝ × ℝ × Vec2) × ℝ → Prop
  | ((_pos, _dir, speed, _ω, _posObs), t) => t ≤ ε ∧ 0 ≤ speed

/-!
We now define a generic `dynamicWindow` loop that later models specialize.
Its safety condition `Safe` is supplied by each model: it checks whether the chosen
acceleration is safe for the measured robot position and speed and the selected
obstacle point. The loop itself does not prescribe a particular safety formula.

The other generic components describe how choices and measurements are made.
`obstacleControl` chooses the obstacle velocity, and `drive` chooses the robot's
commanded acceleration. The function `sense` maps actual position and speed to
measured values, while `actuate` maps commanded acceleration to actual acceleration.
These components let later models reuse the loop with different control choices,
sensing errors, and actuator behavior.
-/

/--
Run the generic dynamic-window loop with the supplied control, safety, sensing,
and actuation components. Each iteration senses the robot state, chooses obstacle
and robot controls, applies actuation, and evolves their joint motion for at most `ε`
time units with a fresh clock. Control steps preserve the robot's physical direction.
Any finite number of iterations, including zero, is allowed. Returns the final state,
including curve radius and obstacle velocity.
-/
def dynamicWindow (b Ω ε : ℝ) (obstacleControl : SetM Vec2) (drive : SetM ℝ)
    (Safe : Vec2 → Vec2 → ℝ → ℝ → Prop)
    (sense : Vec2 → ℝ → SetM (Vec2 × ℝ)) (actuate : ℝ → SetM ℝ)
    (robot : Robot) (posObs vObs : Vec2) (r : ℝ) : SetM Result := do
  let mut (pos, dir, posObs, speed, ω, r, vObs, a) :=
    (robot.pos, robot.dir, posObs, robot.speed, robot.ω, r, vObs, 0)
  let n ← choose ℕ
  for _ in [:n] do
    let (posMeas, speedMeas) ← sense pos speed
    vObs ← obstacleControl
    (a, ω, r, posObs) ← ctrl_robot b Ω drive Safe posMeas posObs speed speedMeas ω r
    let aActual ← actuate a
    ((pos, dir, speed, ω, posObs), _) ← evolve (motionODE aActual r vObs, timeODE)
                                               (domain ε)
                                               ((pos, dir, speed, ω, posObs), 0)
  return { robot := { pos, dir, speed, ω }, posObs, vObs, r }

/--
Static Safety Model.
Repeated control and motion with stationary obstacles and exact sensing and actuation.
A new path uses acceleration `A` and the static-obstacle clearance guard.
(see Model 2, Eqs. (6)--(10), and archive Theorem 1)

See `IJRR17.dynamicWindowSS_safe` in `CPSLib.Examples.IJRR17.Challenge` for its safety claim.
-/
def dynamicWindowSS (A b Ω ε : ℝ) (robot : Robot) (posObs : Vec2) (r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := pure 0) -- obstacle static
    (drive := pure A) -- maximum accelaration for robot
    (Safe := fun posMeas posObs speedMeas _a =>
      stoppingMargin A b (Vobs := 0) ε speedMeas < infNorm (posMeas - posObs))
    (sense := fun pos speed => pure (pos, speed)) -- measurement exact
    (actuate := fun a => pure a) -- measurement exact
    robot posObs 0 r

/-!
## Model 3: Passive Safety With Maximum Accelaration

Obstacles now choose a velocity with magnitude at most `Vobs` at each control step.
The clearance margin includes their possible travel while the robot reacts and
brakes. As before, the robot accelerates at `A` when selecting a new path.
(see Section 6.2)
-/

/--
Choose an obstacle velocity whose speed (Euclidean norm) is at most `Vobs`.
The velocity remains fixed during the following physical phase. (see Eq. (22))
-/
def ctrl_obs (Vobs : ℝ) : SetM Vec2 := do
  let vObs ← chooseFrom {vObs : Vec2 | ‖vObs‖ ≤ Vobs }
  return vObs

/--
Passive Safety Model.
Repeated obstacle control, robot control, and joint motion for moving obstacles.
(see Model 3, Eqs. (21)--(24), and archive Theorem 2)

See `IJRR17.dynamicWindowPS_safe` in `CPSLib.Examples.IJRR17.Challenge` for its safety claim.
-/
def dynamicWindowPS (A b Vobs Ω ε : ℝ) (robot : Robot) (posObs vObs : Vec2) (r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := ctrl_obs Vobs) -- moving obstacle
    (drive := pure A) -- maximum accelaration for robot
    (Safe := fun posMeas posObs speedMeas _a =>
      stoppingMargin A b Vobs ε speedMeas < infNorm (posMeas - posObs))
    (sense := fun pos speed => pure (pos, speed)) -- measurement exact
    (actuate := fun a => pure a) -- measurement exact
    robot posObs vObs r

/-!
## Model 4: Passive-Friendly Safety Of Obstacle Avoidance

The robot leaves additional room for an obstacle to react and brake after the robot
stops. This model adds the obstacle's reaction and braking distance to the robot's
clearance guard. (see Section 6.3)
-/

/--
Distance reserved for an obstacle traveling at speed `Vobs` to react for `τ` time
units and then brake with magnitude `bObs`.
-/
noncomputable def friendlyMargin (bObs τ Vobs : ℝ) : ℝ := Vobs ^ 2 / (2 * bObs) + τ * Vobs

/--
Passive-Friendly Safety Model.
Repeated robot and obstacle control with additional clearance for the obstacle's
reaction and braking distance. (see Model 4, Eqs. (30)--(31), and archive Theorem 3)

See `IJRR17.dynamicWindowPFS_safe` in `CPSLib.Examples.IJRR17.Challenge` for its safety claim.
-/
def dynamicWindowPFS (A b bObs τ Vobs Ω ε : ℝ) (robot : Robot) (posObs vObs : Vec2) (r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := ctrl_obs Vobs)
    (drive := pure A)
    (Safe := fun posMeas posObs speedMeas _ =>
      stoppingMargin A b Vobs ε speedMeas + friendlyMargin bObs τ Vobs <
        infNorm (posMeas - posObs))
    (sense := fun pos speed => pure (pos, speed))
    (actuate := fun a => pure a)
    robot posObs vObs r

/-!
## Model 5: Refined Obstacle Motion

To express the obstacle's ability to stop, we describe its motion separately while
the robot stays fixed. The obstacle follows a fixed direction and chooses an
acceleration at each step, with braking magnitude at most `bObs`. Each physical phase
lasts at most `ε`.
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

/-!
## Model 6: Passive Orientation Safety

The robot may have a limited field of view. Passive orientation safety requires it
to avoid collisions with visible obstacles while moving. It does not guarantee
separation from obstacles outside that field of view: for example, an unseen vehicle
approaching from behind may hit the robot. Avoiding that collision is treated as the
approaching vehicle's responsibility.

This does not let the robot drive freely into its blind spots. When choosing a new
curve, it must leave enough room to stop before its path exits the region it could
see at that moment. Visible obstacles require the usual clearance test as well.

The parameter `γ` is the angular width of the robot's field of view, measured in
radians. The robot sees `γ / 2` to either side of its heading. Along a newly chosen
circular path, it reaches the edge of this region after turning through `γ`, so the
available arc length is `γ * |r|`. The stopping margin must be smaller than this
distance, allowing the robot to stop before entering an unseen area.

The Boolean `visible` records whether the selected obstacle was visible when the
curve was chosen; it is not a continuously updated sensor reading. The variable `β`
tracks angular progress along that curve, starting at zero. While moving, the robot
must either remain separated from the obstacle, or the obstacle must have been
invisible and `|β| < γ`, meaning the robot has not yet left its originally visible
region. This is a weaker guarantee than passive safety for all obstacles.
(see Section 6.4)
-/

/--
The robot and obstacle state, extended with angular progress `β` on the current
curve and a visibility indicator.
-/
structure OrientationResult extends Result where
  β : ℝ
  visible : Bool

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
Choose braking, remaining stopped, or a new curve with enough visible arc to stop.
For a visible obstacle, the new curve must also satisfy the usual clearance guard.
A new curve resets angular progress and chooses angular velocity.
(see Model 6, Eqs. (37)--(39), and archive Theorem 4)
-/
def ctrl_orientation (A b Vobs Ω ε γ : ℝ) (pos posObs : Vec2)
    (speed ω r β : ℝ) (visible : Bool) :=
  -- Brake on the current path.
  (do
    let a := -b
    return (a, ω, r, posObs, β, visible))
    <|>
  -- Remain stopped, without turning.
  (do
    unless (speed = 0) do abort
    let a := 0
    let ω := 0
    return (a, ω, r, posObs, β, visible))
    <|>
  -- Choose a new path with enough clearance and visible arc.
  (do
    let a := A
    let β := 0
    let visible ← choose Bool
    let ω ← chooseFrom {ω : ℝ | -Ω ≤ ω ∧ ω ≤ Ω}
    let r ← chooseFrom {r : ℝ | r ≠ 0 ∧ r * ω = speed}
    let posObs ← choose Vec2
    if visible then
      ensure (stoppingMargin A b Vobs ε speed < infNorm (pos - posObs))
    unless (stoppingMargin A b 0 ε speed < γ * |r|) do abort
    return (a, ω, r, posObs, β, visible))

/--
Passive Orientation Safety Model.
Repeated obstacle control, orientation-aware robot control, and joint motion.
A new path resets angular progress `β` and sets the angular velocity and radius.
Each physical phase uses the controller's choices and starts with a fresh clock.

See `IJRR17.dynamicWindowPOS_safe` in `CPSLib.Examples.IJRR17.Challenge` for its safety claim.
-/
def dynamicWindowPOS (A b Vobs Ω ε γ : ℝ) (robot : Robot) (posObs vObs : Vec2)
    (r β : ℝ) (visible : Bool) : SetM OrientationResult := do
  let mut (pos, dir, posObs, speed, ω, r, vObs, β, visible, a) :=
    (robot.pos, robot.dir, posObs, robot.speed, robot.ω, r, vObs, β, visible, 0)
  let n ← choose ℕ
  for _ in [:n] do
    vObs ← ctrl_obs Vobs
    (a, ω, r, posObs, β, visible) ←
      ctrl_orientation A b Vobs Ω ε γ pos posObs speed ω r β visible
    ((pos, dir, posObs, speed, ω, β), _) ← evolve (orientationODE a r vObs, timeODE)
                                                  (orientationDomain ε)
                                                  ((pos, dir, posObs, speed, ω, β), 0)
  return { robot := { pos, dir, speed, ω }, posObs, vObs, r, β, visible }

/-!
## Model 7: Actual Acceleration

Instead of always using maximum acceleration in the clearance calculation, the robot
chooses an acceleration between `-b` and `A` and checks that particular choice. If it
would stop before `ε`, the margin uses its shorter stopping time. (see Section 7.1)
-/

/--
Choose an acceleration between braking at `-b` and accelerating at `A`.
-/
def driveActual (A b : ℝ) : SetM ℝ := do
  let a ← chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ A}
  return a

/--
Clearance required for the chosen acceleration `a`. If speed stays nonnegative
through `ε`, use the usual reaction-and-braking margin. Otherwise use the distance
until the robot stops, including obstacle travel during that time. (see Eqs. (42)--(44))
-/
noncomputable def actualMargin (b Vobs ε speed a : ℝ) : ℝ :=
  if 0 ≤ speed + a * ε
  then stoppingMargin a b Vobs ε speed
  else -(speed ^ 2) / (2 * a) - Vobs * speed / a

/--
Passive Safety Model with Actual Acceleration.
Repeated control and motion using the clearance required by the selected acceleration.
(see Model 7, Eqs. (41)--(44), and archive Theorem 5)

See `IJRR17.dynamicWindowPSA_safe` in `CPSLib.Examples.IJRR17.Challenge` for its safety claim.
-/
def dynamicWindowPSA (A b Vobs Ω ε : ℝ) (robot : Robot) (posObs vObs : Vec2) (r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := ctrl_obs Vobs) -- moving obstacle
    (drive := driveActual A b) -- chosen acceleration
    (Safe := fun posMeas posObs speedMeas a =>
      actualMargin b Vobs ε speedMeas a < infNorm (posMeas - posObs))
    (sense := fun pos speed => pure (pos, speed)) -- measurement exact
    (actuate := fun a => pure a) -- actuation exact
    robot posObs vObs r

/-!
## Model 8: Location Uncertainty

The measured robot position may differ from its actual position by up to `Δp`.
The controller adds this error allowance to the clearance margin. (see Section 7.2)
-/

/--
Choose a measured position within Euclidean distance `Δp` of the actual position.
Speed is measured exactly in this model.
-/
def locate (Δp : ℝ) (pos : Vec2) (speed : ℝ) : SetM (Vec2 × ℝ) := do
  let posMeasured ← chooseFrom {p : Vec2 | ‖p - pos‖ ≤ Δp}
  return (posMeasured, speed)

/--
Passive Safety Model despite Location Uncertainty.
Repeated control and motion with measured robot position and an enlarged clearance guard.
(see Model 8, Eqs. (45)--(47), and archive Theorem 6)

See `IJRR17.dynamicWindowPSLU_safe` in `CPSLib.Examples.IJRR17.Challenge` for its safety claim.
-/
def dynamicWindowPSLU (A b Vobs Ω ε Δp : ℝ) (robot : Robot) (posObs vObs : Vec2) (r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := ctrl_obs Vobs) -- moving obstacle
    (drive := pure A) -- maximum acceleration for robot
    (Safe := fun posMeas posObs speedMeas _a =>
      stoppingMargin A b Vobs ε speedMeas + Δp < infNorm (posMeas - posObs))
    (sense := locate Δp) -- position uncertainty
    (actuate := fun a => pure a) -- actuation exact
    robot posObs vObs r

/-!
## Model 9: Actuator Uncertainty

The actuator applies only a fraction of the commanded acceleration. The guard
uses the guaranteed braking magnitude `b * Δa`. (see Section 7.2)
-/

/--
Apply a fraction `δa` of the commanded acceleration, with `0 < Δa ≤ δa ≤ 1`.
The positive lower bound guarantees that actuation preserves some braking force.
(see Eq. (49))
-/
def actuate (Δa a : ℝ) : SetM ℝ := do
  let δa ← chooseFrom {δa : ℝ | 0 < Δa ∧ Δa ≤ δa ∧ δa ≤ 1}
  return δa * a

/--
Passive Safety Model despite Actuator Perturbation.
Repeated control and motion with uncertain actuation and reduced guaranteed braking.
(see Model 9, Eqs. (48)--(50), and archive Theorem 7)

See `IJRR17.dynamicWindowPSAP_safe` in `CPSLib.Examples.IJRR17.Challenge` for its safety claim.
-/
def dynamicWindowPSAP (A b Vobs Ω ε Δa : ℝ) (robot : Robot) (posObs vObs : Vec2) (r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := ctrl_obs Vobs) -- moving obstacle
    (drive := pure A) -- maximum acceleration for robot
    (Safe := fun posMeas posObs speedMeas _a =>
      stoppingMargin A (b * Δa) Vobs ε speedMeas < infNorm (posMeas - posObs))
    (sense := fun pos speed => pure (pos, speed)) -- measurement exact
    (actuate := actuate Δa) -- actuator uncertainty
    robot posObs vObs r

/-!
## Model 10: Velocity Uncertainty

The controller uses an upper estimate of speed consistent with the measurement
and its error bound `Δs`. Physical motion still uses the actual speed. (see Section 7.2)
-/

/--
Choose a nonnegative speed measurement within `Δs` of the actual speed.
Return the unchanged position and the conservative speed estimate `speedMeas + Δs`.
(see Eq. (52))
-/
def sense (Δs : ℝ) (pos : Vec2) (speed : ℝ) : SetM (Vec2 × ℝ) := do
  let speedMeasured ← chooseFrom {s : ℝ | 0 ≤ s ∧ speed - Δs ≤ s ∧ s ≤ speed + Δs}
  return (pos, speedMeasured + Δs)

/--
Passive Safety Model despite Velocity Uncertainty.
Repeated control and motion using a conservative speed estimate in the clearance guard.
The test for remaining stopped reads the true speed, as in the paper: it describes
physics, not a decision of the robot. (see Model 10, Eqs. (51)--(53), and archive Theorem 8)

See `IJRR17.dynamicWindowPSVU_safe` in `CPSLib.Examples.IJRR17.Challenge` for its safety claim.
-/
def dynamicWindowPSVU (A b Vobs Ω ε Δs : ℝ) (robot : Robot) (posObs vObs : Vec2) (r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := ctrl_obs Vobs) -- moving obstacle
    (drive := pure A) -- maximum acceleration for robot
    (Safe := fun posMeas posObs speedMeas _a =>
      stoppingMargin A b Vobs ε speedMeas < infNorm (posMeas - posObs))
    (sense := sense Δs) -- speed uncertainty
    (actuate := fun a => pure a) -- actuation exact
    robot posObs vObs r

/-!
## Model 11: Asynchronous Obstacle Control

Obstacles may change velocity several times between robot control steps. A shared
clock limits the combined duration of those motion segments to `ε`, while robot
acceleration and curve radius remain fixed. Both loops allow any finite number of
iterations, including zero. (see Section 7.3)
-/

/--
Passive Safety Model with Asynchronous Obstacle Control.
Each robot-control step starts a fresh clock. The inner loop chooses obstacle
velocities and evolves joint motion without resetting it, so all inner steps
together last at most `ε`. (see Model 11, Eq. (54), and archive Theorem 9)

See `IJRR17.dynamicWindowPSNS_safe` in `CPSLib.Examples.IJRR17.Challenge` for its safety claim.
-/
def dynamicWindowPSNS (A b Vobs Ω ε : ℝ) (robot : Robot) (posObs vObs : Vec2)
    (r : ℝ) : SetM Result := do
  let mut (pos, dir, posObs, speed, ω, r, vObs, a) :=
    (robot.pos, robot.dir, posObs, robot.speed, robot.ω, r, vObs, 0)
  let n ← choose ℕ
  for _ in [:n] do
    (a, ω, r, posObs) ← ctrl_robot b Ω (drive := pure A)
                         (Safe := fun posMeas posObs speedMeas _a =>
                            stoppingMargin A b Vobs ε speedMeas <
                              infNorm (posMeas - posObs)) pos posObs speed speed ω r
    let mut t := 0
    let m ← choose ℕ
    for _ in [:m] do
      vObs ← ctrl_obs Vobs
      ((pos, dir, speed, ω, posObs), t) ← evolve (motionODE a r vObs, timeODE)
                                                 (domain ε)
                                                 ((pos, dir, speed, ω, posObs), t)
  return { robot := { pos, dir, speed, ω }, posObs, vObs, r }

/-!
## Model 12: Multiple Tracked Obstacles

The robot now tracks a set of obstacle identities, each with its own position,
velocity, and speed bound. Its chosen acceleration must pass the clearance test for
every active obstacle. A quantified ODE evolves their positions alongside the robot
for a common duration. (see Section 7.4; not in the archive)
-/

/-- An obstacle's identity. -/
abbrev Obstacle := ℕ

/--
The robot state and the position and velocity of each obstacle. Only the obstacles in
the program's `obsIds` are tracked; the others keep their values.
-/
structure NobsResult where
  robot : Robot
  posObs : Obstacle → Vec2
  vObs : Obstacle → Vec2
  r : ℝ

/--
Choose a finite sequence of velocity updates for active obstacles.
Positions and unselected velocities stay fixed during control. (see Eq. (56))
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

/--
Brake, remain stopped, or choose a new curve that leaves enough clearance for
every active obstacle. The controller keeps the tracked positions. (see Eq. (55))
-/
def ctrl_robotNobs (A b Ω ε : ℝ) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (pos : Vec2) (posObs : Obstacle → Vec2) (speed ω r : ℝ) : SetM (ℝ × ℝ × ℝ) :=
  -- Brake on the current path.
  (do
    let a := -b
    return (a, ω, r))
    <|>
  -- Remain stopped, without turning.
  (do
    unless (speed = 0) do abort
    let a := 0
    let ω := 0
    return (a, ω, r))
    <|>
  -- Choose a new curve with enough clearance for every active obstacle.
  (do
    let a ← driveActual A b
    let ω ← chooseFrom {ω : ℝ | -Ω ≤ ω ∧ ω ≤ Ω}
    let r ← chooseFrom {r : ℝ | r ≠ 0 ∧ r * ω = speed}
    ensure (∀ i ∈ obsIds, actualMargin b (Vobs i) ε speed a < infNorm (pos - posObs i))
    return (a, ω, r))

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
Repeat obstacle control, robot control, and joint motion. The robot, active
obstacles, and clock evolve for the same duration. The result contains
the robot state and a position and velocity for each obstacle ID. Any finite
number of iterations, including zero, is allowed. (see Model 12, Eqs. (55)--(58))

See `IJRR17.dynamicWindowNobs_safe` in `CPSLib.Examples.IJRR17.Challenge` for its safety claim.
-/
def dynamicWindowNobs (A b Ω ε : ℝ) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (robot : Robot) (posObs vObs : Obstacle → Vec2) (r : ℝ) :
    SetM NobsResult := do
  let mut (pos, dir, posObs, speed, ω, r, vObs, a) :=
    (robot.pos, robot.dir, posObs, robot.speed, robot.ω, r, vObs, 0)
  let n ← choose ℕ
  for _ in [:n] do
    vObs ← ctrl_obstacles obsIds Vobs vObs
    (a, ω, r) ← ctrl_robotNobs A b Ω ε obsIds Vobs pos posObs speed ω r
    ((pos, dir, speed, ω), posObs, _) ←
      evolve (robotMotionODE a r, obstaclesQODE obsIds vObs, timeODE)
             (nobsDomain ε)
             ((pos, dir, speed, ω), posObs, 0)
  return { robot := { pos, dir, speed, ω }, posObs, vObs, r }

/-!
## Model 13: Waypoint Navigation

On a straight path, the robot aims to enter a waypoint region around `g` while
remaining below its far boundary `g + Δg`. Its controller can brake, stay stopped,
accelerate fully, or choose an acceleration that respects the approach-speed bound
`Vg`. (see Section 8.1)
-/

/--
The position `pos` and speed `speed` of a robot moving along a straight path.
-/
structure WaypointResult where
  pos : ℝ
  speed : ℝ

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
Choose between braking, remaining stopped, accelerating fully, and selecting an
acceleration for the waypoint approach. (see Eqs. (64)--(67))
-/
def waypointControl (A b ε g Δg Vg pos speed : ℝ) : SetM ℝ :=
  -- Brake.
  (do
    let a := -b
    return a)
    <|>
  -- Remain stopped.
  (do
    unless (speed = 0) do abort
    let a := 0
    return a)
    <|>
  -- Accelerate fully if there is enough room and the speed limit is respected.
  (do
    unless (pos + stoppingMargin A b 0 ε speed < g + Δg ∧
      speed + A * ε ≤ Vg) do abort
    let a := A
    return a)
    <|>
  -- Choose an acceleration within the approach-speed and actuator bounds.
  (do
    unless (pos ≤ g - Δg ∧ speed ≤ Vg) do abort
    let a ← chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ (Vg - speed) / ε ∧ a ≤ A}
    return a)

/--
Waypoint Navigation Model.
Repeated waypoint control and straight-line motion, with a fresh clock each step.
Any finite number of iterations, including zero, is allowed.
(see Model 13, Eqs. (63)--(68))

See `IJRR17.dynamicWindowWP_live` in `CPSLib.Examples.IJRR17.Challenge` for its safety and liveness
claims.
-/
def dynamicWindowWP (A b ε g Δg Vg pos speed : ℝ) : SetM WaypointResult := do
  let mut (pos, speed) := (pos, speed)
  let n ← choose ℕ
  for _ in [:n] do
    let a ← waypointControl A b ε g Δg Vg pos speed
    ((pos, speed), _) ← evolve (lineMotion a, timeODE) (lineDomain ε) ((pos, speed), 0)
  return { pos, speed }

/-!
## Model 14: Intersection Navigation

The robot and an obstacle approach an intersection along separate straight paths.
The robot chooses whether to accelerate through, coast through, or fall back to
braking or waiting. The branch order gives priority to the crossing tests.
(see Section 8.2)
-/

/--
The robot's position and speed, together with obstacle position `posObs` and speed `vObs`.
Both paths place the intersection at coordinate zero.
-/
structure IntersectionResult extends WaypointResult where
  posObs : ℝ
  vObs : ℝ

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

/--
Choose acceleration freely after either vehicle has passed the intersection.
Otherwise, try the accelerating and coasting crossing tests in order, then fall
back to braking, remaining stopped, or accelerating before the intersection.
The branch order gives priority to the first satisfied test. (see Eq. (72) and archive
Theorem 12)
-/
def intersectionControl (A b Vmin ε pos speed posObs vObs : ℝ) : SetM ℝ := do
  if AfterX pos posObs then
    driveActual A b
  else if PassFaster A Vmin ε pos speed posObs vObs then
    let a ← chooseFrom {a : ℝ | 0 ≤ a ∧ a ≤ A}
    return a
  else if PassCoast Vmin pos speed posObs then
    let a := 0
    return a
  else
    (do
      let a := -b
      return a)
      <|>
    (do
      unless (speed = 0) do abort
      let a := 0
      return a)
      <|>
    (do
      unless (pos + stoppingMargin A b 0 ε speed < 0) do abort
      let a := A
      return a)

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

/--
Intersection Navigation Model.
Repeated obstacle acceleration choices, intersection control, and joint motion.
Each physical phase starts with clock zero and lasts at most `ε`. Any finite
number of iterations, including zero, is allowed. The obstacle's acceleration is
bounded by the robot's `-b` and `A`. (see Model 14, Eqs. (70)--(75))

See `IJRR17.dynamicWindowCX_live` in `CPSLib.Examples.IJRR17.Challenge` for its safety and liveness
claims.
-/
def dynamicWindowCX (A b Vmin ε pos speed posObs vObs : ℝ) : SetM IntersectionResult := do
  let mut (pos, speed, posObs, vObs) := (pos, speed, posObs, vObs)
  let n ← choose ℕ
  for _ in [:n] do
    let aObs ← driveActual A b
    let a ← intersectionControl A b Vmin ε pos speed posObs vObs
    ((pos, speed, posObs, vObs), _) ← evolve (intersectionMotion a aObs, timeODE)
                                             (intersectionDomain ε Vmin)
                                             ((pos, speed, posObs, vObs), 0)
  return { pos, speed, posObs, vObs }

end IJRR17
