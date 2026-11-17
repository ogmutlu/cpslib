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

Let us start with some definitions that will be useful for the robot models.
-/

open CPSLib

namespace IJRR17

abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/--
Rotate a planar direction counterclockwise by a right angle.
-/
@[simp] def perp (dir : Vec2) : Vec2 := !₂[-dir 1, dir 0]

/--
The maximum absolute coordinate, used to express conservative clearance guards.
-/
def infNorm (pos : Vec2) : ℝ := max |pos 0| |pos 1|

/--
Squared Euclidean separation, matching the polynomial archive postconditions.
-/
def distanceSq (pos obs : Vec2) : ℝ :=
  (pos 0 - obs 0) ^ 2 + (pos 1 - obs 1) ^ 2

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
- `obs`: current chosen obstacle point, represents the relevant part of an obstacle.
- `ω`: current angular velocity, `ω > 0` means turning left (counterclockwise)
- `r`: current signed curve radius.
-/
def ctrl_robot (b Ω : ℝ) (drive : SetM ℝ) (Safe : Vec2 → Vec2 → ℝ → ℝ → Prop)
    (posMeas obs : Vec2) (speed speedMeas ω r : ℝ) :=
  -- Brake on the current path.
  (do
    let a := -b
    return (a, ω, r, obs))
    <|>
  -- Remain stopped, without turning.
  (do
    unless (speed = 0) do abort
    let a := 0
    let ω := 0
    return (a, ω, r, obs))
    <|>
  -- Choose acceleration and a new path that pass the supplied safety test.
  (do
    let a ← drive
    let ω ← chooseFrom {ω : ℝ | -Ω ≤ ω ∧ ω ≤ Ω}
    let r ← chooseFrom {r : ℝ | r ≠ 0 ∧ r * ω = speed}
    let obs ← choose Vec2
    ensure (Safe posMeas obs speedMeas a)
    return (a, ω, r, obs))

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
- `pos`, `dir`: robot position and direction in the plane.
- `obs`, `vObs`: selected obstacle position and velocity.
- `speed`, `ω`, `r`: robot speed, angular velocity, and signed curve radius.
-/
structure Result where
  pos : Vec2
  dir : Vec2
  obs : Vec2
  speed : ℝ
  ω : ℝ
  r : ℝ
  vObs : Vec2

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
Holds when the robot and obstacle have more clearance than the stopping margin.
The margin accounts for robot acceleration and obstacle travel before the robot stops.
-/
@[reducible]
def EnoughClearance (A b Vobs ε : ℝ) (pos obs : Vec2) (speed : ℝ) : Prop :=
  stoppingMargin A b Vobs ε speed < infNorm (pos - obs)

/--
Joint robot and obstacle motion with constant acceleration `a`, radius `r`, and
obstacle velocity `vObs`. The robot follows its `dir`, which rotates at angular
velocity `ω`; changing speed also changes angular velocity by `a / r`. (see Eq. (24))
-/
noncomputable def motionODE (a r : ℝ) (vObs : Vec2)
  | ((_pos : Vec2), dir, (_obs : Vec2), (speed : ℝ), (ω : ℝ)) =>
    (speed • dir, ω • perp dir, vObs, a, a / r)

@[simp] def timeODE : ℝ → ℝ := fun _t => 1

/--
Continuous motion lasts at most `ε` time units after a clock reset and keeps
robot speed nonnegative. It may stop at any earlier time.
-/
def domain (ε : ℝ) : (Vec2 × Vec2 × Vec2 × ℝ × ℝ) × ℝ → Prop
  | ((_pos, _dir, _obs, speed, _ω), t) => t ≤ ε ∧ 0 ≤ speed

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
    (pos dir obs vObs : Vec2) (speed ω r : ℝ) : SetM Result := do
  let mut (pos, dir, obs, speed, ω, r, vObs, a) := (pos, dir, obs, speed, ω, r, vObs, 0)
  let n ← choose ℕ
  for _ in [:n] do
    let (posMeas, speedMeas) ← sense pos speed
    vObs ← obstacleControl
    (a, ω, r, obs) ← ctrl_robot b Ω drive Safe posMeas obs speed speedMeas ω r
    let aActual ← actuate a
    ((pos, dir, obs, speed, ω), _) ← evolve (motionODE aActual r vObs, timeODE) (domain ε)
                                            ((pos, dir, obs, speed, ω), 0)
  return { pos, dir, obs, speed, ω, r, vObs }

/--
Static Safety Model.
Repeated control and motion with stationary obstacles and exact sensing and actuation.
A new path uses acceleration `A` and the static-obstacle clearance guard.
See `IJRR17.dwss_safe` in `CPSLib.Examples.IJRR17.Challenge`.
-/
def dynamicWindowSS (A b Ω ε : ℝ) (pos dir obs : Vec2) (speed ω r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := pure 0) -- obstacle static
    (drive := pure A) -- maximum accelaration for robot
    (Safe := fun pos obs speed _a => EnoughClearance A b (Vobs := 0) ε pos obs speed)
    (sense := fun pos speed => pure (pos, speed)) -- measurement exact
    (actuate := fun a => pure a) -- measurement exact
    pos dir obs 0 speed ω r

/-!
## Model 3: Passive Safety

Obstacles now choose a velocity with magnitude at most `Vobs` at each control step.
The clearance margin includes their possible travel while the robot reacts and
brakes. As before, the robot accelerates at `A` when selecting a new path.
(see Theorem 2)
-/

/--
Choose an obstacle velocity whose speed (Euclidean norm) is at most `Vobs`.
The velocity remains fixed during the following physical phase. (see Eq. (22))
-/
def ctrl_obs (Vobs : ℝ) : SetM Vec2 := do
  let vObs ← chooseFrom {vObs : Vec2 | ‖vObs‖ ≤ Vobs }
  return vObs

/--
Repeated obstacle control, robot control, and joint motion for moving obstacles.
-/
def dynamicWindowPS (A b Vobs Ω ε : ℝ) (pos dir obs vObs : Vec2) (speed ω r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := ctrl_obs Vobs) -- moving obstacle
    (drive := pure A) -- maximum accelaration for robot
    (Safe := fun pos obs speed _a => EnoughClearance A b Vobs ε pos obs speed)
    (sense := fun pos speed => pure (pos, speed)) -- measurement exact
    (actuate := fun a => pure a) -- measurement exact
    pos dir obs vObs speed ω r

/-!
## Model 4: Passive-Friendly Safety

The robot leaves additional room for an obstacle to react and brake after the robot
stops. This model adds the obstacle's reaction and braking distance to the robot's
clearance guard. (see Theorem 3)
-/

/--
Distance reserved for an obstacle traveling at speed `Vobs` to react for `τ` time
units and then brake with magnitude `bo`.
-/
noncomputable def friendlyMargin (bo τ Vobs : ℝ) : ℝ := Vobs ^ 2 / (2 * bo) + τ * Vobs

/--
Repeated robot and obstacle control with additional clearance for the obstacle's
reaction and braking distance.
See `IJRR17.dwpfs_safe` in `CPSLib.Examples.IJRR17.Challenge`.
-/
def dynamicWindowPFS (A b bo τ Vobs Ω ε : ℝ) (pos dir obs vObs : Vec2) (speed ω r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := ctrl_obs Vobs)
    (drive := pure A)
    (Safe := fun pos obs speed _ =>
      stoppingMargin A b Vobs ε speed + friendlyMargin bo τ Vobs < infNorm (pos - obs))
    (sense := fun pos speed => pure (pos, speed))
    (actuate := fun a => pure a)
    pos dir obs vObs speed ω r

/-!
## Model 5: Refined Obstacle Motion

To express the obstacle's ability to stop, we describe its motion separately while
the robot stays fixed. The obstacle follows a fixed direction and chooses an
acceleration at each step, with braking magnitude at most `bo`. Each physical phase
lasts at most `ε`; the reaction allowance `τ` is used in the clearance margin above.
(see Theorem 3 and the archive's refined-obstacle program)
-/

/--
An obstacle moves in the fixed direction `obsDir`, with speed `obsSpeed`
and constant acceleration `obsAcceleration` during each physical phase.
-/
def obstacleMotion (obsDir : Vec2) (obsAcceleration : ℝ) : Vec2 × ℝ → Vec2 × ℝ :=
  fun (_obs, obsSpeed) => (obsSpeed • obsDir, obsAcceleration)

/--
The obstacle keeps nonnegative speed and evolves for at most `ε` time units.
-/
def obstacleDomain (ε : ℝ) : (Vec2 × ℝ) × ℝ → Prop :=
  fun ((_obs, obsSpeed), t) => 0 ≤ obsSpeed ∧ t ≤ ε

/--
Repeated obstacle acceleration choices and motion along a fixed direction.
Each choice is at least `-bo` and satisfies `obsSpeed + obsAcceleration * ε ≤ Vobs`.
Motion may end before `ε`; any finite number of control steps, including zero, is permitted.
-/
def obstacle (bo Vobs ε : ℝ) (obsDir obs : Vec2) (obsSpeed : ℝ) := do
  let mut (obs, obsSpeed) := (obs, obsSpeed)
  let n ← choose ℕ
  for _ in [:n] do
    let obsAcceleration ← chooseFrom
      {a : ℝ | -bo ≤ a ∧ obsSpeed + a * ε ≤ Vobs}
    let (res, _t) ← evolve (obstacleMotion obsDir obsAcceleration, timeODE)
      (obstacleDomain ε) ((obs, obsSpeed), 0)
    (obs, obsSpeed) := res
  return (obs, obsSpeed)

/-!
## Model 6: Passive Orientation Safety

The robot may have a limited field of view. When an obstacle is visible, the usual
clearance test applies. For a new curve, the robot also reserves enough visible arc
to stop before leaving the angular range `γ`. The state tracks angular progress `β`
since the curve was selected and a visibility indicator `visible`. (see Theorem 4)
-/

/--
The robot and obstacle state, extended with angular progress `β` on the current
curve and a visibility indicator. Positive `visible` means the obstacle is visible.
-/
structure OrientationResult extends Result where
  β : ℝ
  visible : ℝ

/--
Joint motion with an additional angular-progress variable: `β` changes at rate `ω`.
The remaining components evolve as in `motion`.
-/
noncomputable def orientationMotion (a r : ℝ) (vObs : Vec2) :=
  fun ((_pos : Vec2), dir, (_obs : Vec2), (speed : ℝ), (ω : ℝ), (_β : ℝ)) =>
    (speed • dir, ω • perp dir, vObs, a, a / r, ω)

/--
Motion keeps robot speed nonnegative and the local clock at most `ε`.
-/
def orientationDomain (ε : ℝ) : (Vec2 × Vec2 × Vec2 × ℝ × ℝ × ℝ) × ℝ → Prop :=
  fun ((_pos, _dir, _obs, speed, _ω, _β), t) => t ≤ ε ∧ 0 ≤ speed

/--
Choose braking, remaining stopped, or a new curve with enough visible arc to stop.
For a visible obstacle, the new curve must also satisfy the usual clearance guard.
A new curve resets angular progress. The surrounding program establishes `r * ω = speed`
before motion; this controller places no bound on angular velocity. (see Theorem 4)
-/
def orientationControl (A b Vobs ε γ : ℝ) (pos obs : Vec2) (speed ω r β visible : ℝ) :=
  -- Brake on the current path.
  (do
    let a := -b
    return (a, ω, r, obs, β, visible))
    <|>
  -- Remain stopped, without turning.
  (do
    unless (speed = 0) do abort
    let a := 0
    let ω := 0
    return (a, ω, r, obs, β, visible))
    <|>
  -- Choose a new path with enough clearance and visible arc.
  (do
    let r ← chooseFrom {r : ℝ | r ≠ 0}
    let obs ← choose Vec2
    let visible ← choose ℝ
    if 0 < visible then
      ensure (EnoughClearance A b Vobs ε pos obs speed)
    unless (stoppingMargin A b 0 ε speed < γ * |r|) do abort
    let a := A
    let β := 0
    return (a, ω, r, obs, β, visible))

/--
Repeated obstacle control, orientation-aware robot control, and joint motion.
Before evolving, the program chooses angular velocity consistent with speed and
radius. A new path resets angular progress `β`.
See `IJRR17.dwpos_safe` in `CPSLib.Examples.IJRR17.Challenge`.
-/
def dynamicWindowPOS (A b Vobs ε γ : ℝ) (pos dir obs vObs : Vec2)
    (speed ω r β visible : ℝ) : SetM OrientationResult := do
  let mut (pos, dir, obs, speed, ω, r, vObs, β, visible) :=
    (pos, dir, obs, speed, ω, r, vObs, β, visible)
  let n ← choose ℕ
  for _ in [:n] do
    vObs ← ctrl_obs Vobs
    let (a, ωNew, rNew, obsNew, βNew, visibleNew) ←
      orientationControl A b Vobs ε γ pos obs speed ω r β visible
    ω := ωNew
    r := rNew
    obs := obsNew
    β := βNew
    visible := visibleNew
    ω ← chooseFrom {ω : ℝ | ω * r = speed}
    let (res, _t) ← evolve (orientationMotion a r vObs, timeODE) (orientationDomain ε)
      ((pos, dir, obs, speed, ω, β), 0)
    (pos, dir, obs, speed, ω, β) := res
  return { pos, dir, obs, speed, ω, r, vObs, β, visible }

/-!
## Model 7: Actual Acceleration

Instead of always using maximum acceleration in the clearance calculation, the robot
chooses an acceleration between `-b` and `A` and checks that particular choice. If it
would stop before `ε`, the margin uses its shorter stopping time. (see Theorem 5)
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
  if 0 ≤ speed + a * ε then stoppingMargin a b Vobs ε speed
  else -(speed ^ 2) / (2 * a) - Vobs * speed / a

/--
Repeated control and motion using the clearance required by the selected acceleration.
See `IJRR17.dwpsa_safe` in `CPSLib.Examples.IJRR17.Challenge`.
-/
def dynamicWindowPSA (A b Vobs Ω ε : ℝ) (pos dir obs vObs : Vec2) (speed ω r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := ctrl_obs Vobs)
    (drive := driveActual A b)
    (Safe := fun pos obs speed a =>
      actualMargin b Vobs ε speed a < infNorm (pos - obs))
    (sense := fun pos speed => pure (pos, speed))
    (actuate := fun a => pure a)
    pos dir obs vObs speed ω r

/-!
## Model 8: Location Uncertainty

The measured robot position may differ from its actual position by up to `Δp`.
The controller adds this error allowance to the clearance margin. (see Theorem 6)
-/

/--
Choose a measured position within Euclidean distance `Δp` of the actual position.
Speed is measured exactly in this model.
-/
def locate (Δp : ℝ) (pos : Vec2) (speed : ℝ) : SetM (Vec2 × ℝ) := do
  let posMeas ← chooseFrom
    {posMeas : Vec2 | distanceSq posMeas pos ≤ Δp ^ 2}
  return (posMeas, speed)

/--
Repeated control and motion with uncertain robot position and an enlarged guard.
See `IJRR17.dwpslu_safe` in `CPSLib.Examples.IJRR17.Challenge`.
-/
def dynamicWindowPSLU (A b Vobs Ω ε Δp : ℝ) (pos dir obs vObs : Vec2) (speed ω r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := ctrl_obs Vobs)
    (drive := pure A)
    (Safe := fun pos obs speed _ =>
      stoppingMargin A b Vobs ε speed + Δp < infNorm (pos - obs))
    (sense := locate Δp)
    (actuate := fun a => pure a)
    pos dir obs vObs speed ω r

/-!
## Model 9: Actuator Uncertainty

The actuator applies only a fraction of the commanded acceleration. The guard
uses the guaranteed braking magnitude `b * Δa`. (see Theorem 7)
-/

/--
Apply a fraction `δa` of the commanded acceleration, with `Δa ≤ δa ≤ 1`.
-/
def actuate (Δa a : ℝ) : SetM ℝ := do
  let δa ← chooseFrom {δa : ℝ | Δa ≤ δa ∧ δa ≤ 1}
  return δa * a

/--
Repeated control and motion with uncertain actuation and reduced guaranteed braking.
See `IJRR17.dwpsap_safe` in `CPSLib.Examples.IJRR17.Challenge`.
-/
def dynamicWindowPSAP (A b Vobs Ω ε Δa : ℝ) (pos dir obs vObs : Vec2) (speed ω r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := ctrl_obs Vobs)
    (drive := pure A)
    (Safe := fun pos obs speed _ => EnoughClearance A (b * Δa) Vobs ε pos obs speed)
    (sense := fun pos speed => pure (pos, speed))
    (actuate := actuate Δa)
    pos dir obs vObs speed ω r

/-!
## Model 10: Velocity Uncertainty

The controller uses an upper estimate of speed consistent with the measurement
and its error bound `Δs`. Physical motion still uses the actual speed. (see Theorem 8)
-/

/--
Returns the maximum speed consistent with the measured nonnegative speed.
-/
def sense (Δs : ℝ) (pos : Vec2) (speed : ℝ) : SetM (Vec2 × ℝ) := do
  let speedMeas ← chooseFrom
    {speedMeas : ℝ |
      0 ≤ speedMeas ∧ speed - Δs ≤ speedMeas ∧ speedMeas ≤ speed + Δs}
  return (pos, speedMeas + Δs)

/--
Repeated control and motion using a conservative speed estimate in the safety guard.
See `IJRR17.dwpsvu_safe` in `CPSLib.Examples.IJRR17.Challenge`.
-/
def dynamicWindowPSVU (A b Vobs Ω ε Δs : ℝ) (pos dir obs vObs : Vec2) (speed ω r : ℝ) :=
  dynamicWindow b Ω ε
    (obstacleControl := ctrl_obs Vobs)
    (drive := pure A)
    (Safe := fun pos obs speed _ => EnoughClearance A b Vobs ε pos obs speed)
    (sense := sense Δs)
    (actuate := fun a => pure a)
    pos dir obs vObs speed ω r

/-!
## Model 11: Asynchronous Obstacle Control

Obstacles may change velocity several times between robot control steps. A shared
clock limits the combined duration of those motion segments to `ε`, while robot
acceleration and curve radius remain fixed. Both loops allow any finite number of
iterations, including zero. (see Theorem 9)
-/

/--
The clock is reset only at the outer robot-control step. Each inner obstacle
step continues that same clock, preserving the total reaction bound `ε`.
-/
def dynamicWindowPSNS (A b Vobs Ω ε : ℝ) (pos dir obs vObs : Vec2)
    (speed ω r : ℝ) : SetM Result := do
  let mut (pos, dir, obs, speed, ω, r, vObs) :=
    (pos, dir, obs, speed, ω, r, vObs)
  let n ← choose ℕ
  for _ in [:n] do
    let (a, ωNew, rNew, obsNew) ←
      ctrl_robot b Ω (pure A) (fun pos obs speed _ => EnoughClearance A b Vobs ε pos obs speed)
        pos obs speed speed ω r
    ω := ωNew
    r := rNew
    obs := obsNew
    let mut t : ℝ := 0
    let m ← choose ℕ
    for _ in [:m] do
      vObs ← ctrl_obs Vobs
      let (res, tNew) ← evolve (motionODE a r vObs, timeODE) (domain ε)
        ((pos, dir, obs, speed, ω), t)
      (pos, dir, obs, speed, ω) := res
      t := tNew
  return { pos, dir, obs, speed, ω, r, vObs }

/-!
## Model 13: Waypoint Navigation

On a straight path, the robot aims to enter a waypoint region around `g` while
remaining below its far boundary `g + Δg`. Its controller can brake, stay stopped,
accelerate fully, or choose an acceleration that respects the approach-speed bound
`Vg`. (see Theorem 11)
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
Archive Theorem 11's four control branches. The last branch uses independent
bounds `a ≤ (Vg-speed)/ε` and `a ≤ A`, as in the executable archive.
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
Repeated waypoint control and straight-line motion, with a fresh clock each step.
The program permits any finite number of iterations, including zero.
See `IJRR17.dwwp_live` in `CPSLib.Examples.IJRR17.Challenge`.
-/
def dynamicWindowWP (A b ε g Δg Vg pos speed : ℝ) : SetM WaypointResult := do
  let mut (pos, speed) := (pos, speed)
  let n ← choose ℕ
  for _ in [:n] do
    let a ← waypointControl A b ε g Δg Vg pos speed
    let (res, _t) ← evolve (lineMotion a, timeODE) (lineDomain ε) ((pos, speed), 0)
    (pos, speed) := res
  return { pos, speed }

/-!
## Model 14: Intersection Navigation

The robot and an obstacle approach an intersection along separate straight paths.
The robot chooses whether to accelerate through, coast through, or fall back to
braking or waiting. The branch order gives priority to the crossing tests.
(see Theorem 12)
-/

/--
The robot's position and speed, together with obstacle position `obs` and speed `vObs`.
Both paths place the intersection at coordinate zero.
-/
structure IntersectionResult extends WaypointResult where
  obs : ℝ
  vObs : ℝ

/--
Holds when either the robot or the obstacle has already passed the intersection.
-/
@[reducible]
def AfterX (pos obs : ℝ) : Prop := 0 < pos ∨ 0 < obs

/--
Holds when the robot is moving and the crossing test permits acceleration.
The alternatives compare obstacle position at the robot's coasting arrival time
or use the obstacle's minimum speed and the robot's increased speed.
-/
@[reducible]
def PassFaster (A Vmin ε pos speed obs vObs : ℝ) : Prop :=
  0 < speed ∧ (obs + vObs * (-pos / speed) + A / 2 * (-pos / speed) ^ 2 < 0 ∨
    0 < obs + Vmin * (-pos) / (speed + A * ε))

/--
Holds when the robot is moving and, using the obstacle's minimum speed, the obstacle
will have passed the intersection by the robot's coasting arrival time.
-/
@[reducible]
def PassCoast (Vmin pos speed obs : ℝ) : Prop :=
  0 < speed ∧ 0 < obs + Vmin * (-pos) / speed

/--
Ordered controller branches of archive Theorem 12, not nondeterministic tests
that would also permit the fallback when an earlier condition holds.
-/
def intersectionControl (A b Vmin ε pos speed obs vObs : ℝ) : SetM ℝ := do
  if AfterX pos obs then
    driveActual A b
  else if PassFaster A Vmin ε pos speed obs vObs then
    let a ← chooseFrom {a : ℝ | 0 ≤ a ∧ a ≤ A}
    return a
  else if PassCoast Vmin pos speed obs then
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
Straight-line robot and obstacle motion, with constant accelerations `a` and `obsAcceleration`.
Each position changes at its corresponding speed.
-/
def intersectionMotion (a obsAcceleration : ℝ) : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ :=
  fun (_pos, speed, _obs, vObs) => (speed, a, vObs, obsAcceleration)

/--
Motion keeps robot speed nonnegative, obstacle speed at least `Vmin`, and the
local clock at most `ε`.
-/
def intersectionDomain (ε Vmin : ℝ) : (ℝ × ℝ × ℝ × ℝ) × ℝ → Prop :=
  fun ((_pos, speed, _obs, vObs), t) => t ≤ ε ∧ 0 ≤ speed ∧ Vmin ≤ vObs

/--
Repeated obstacle acceleration choices, intersection control, and joint motion.
Each continuous phase starts with clock zero; any finite number of iterations,
including zero, is permitted.
See `IJRR17.dwcx_live` in `CPSLib.Examples.IJRR17.Challenge`.
-/
def dynamicWindowCX (A b Vmin ε pos speed obs vObs : ℝ) : SetM IntersectionResult := do
  let mut (pos, speed, obs, vObs) := (pos, speed, obs, vObs)
  let n ← choose ℕ
  for _ in [:n] do
    let obsAcceleration ← driveActual A b
    let a ← intersectionControl A b Vmin ε pos speed obs vObs
    let (res, _t) ← evolve (intersectionMotion a obsAcceleration, timeODE)
      (intersectionDomain ε Vmin) ((pos, speed, obs, vObs), 0)
    (pos, speed, obs, vObs) := res
  return { pos, speed, obs, vObs }

end IJRR17
