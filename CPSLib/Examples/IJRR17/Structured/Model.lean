import CPSLib.Examples.IJRR17.Defs
import CPSLib.Stdlib.Models
import CPSLib.Tactic.ShowHP

/-!
# Ground-Robot Obstacle Avoidance and Navigation (IJRR17): the paper's models as hybrid models

A ground robot drives among obstacles, some of which move. It steers along circular arcs: at every
decision it may brake, stay where it is if it is stopped, or take a new curve with a new
acceleration. Between two decisions up to `ε` time passes, in which the robot cannot react while
the obstacles keep moving. Before it takes a new curve, the robot must therefore check that it
could still stop in time, whatever the obstacles do until its next decision.

Against moving obstacles the robot cannot avoid every collision: an obstacle may run into a robot
that stands still. The paper therefore asks for *passive safety*: if a collision happens, the
robot is stopped. Two variants follow: *passive-friendly safety* also leaves the obstacle room to
stop, and *passive orientation safety* protects only against the obstacles the robot could see.

The case study IJRR17 builds this up in fourteen models, all variations of one controller:
- Model 1, a parametric controller: the robot's choices, with the clearance test left open.
- Models 2 to 5, obstacle avoidance: static obstacles (2), moving obstacles (3), and moving
  obstacles that must be able to stop as well (4, with the obstacle's stopping in 5).
- Model 6, a limited field of view.
- Models 7 to 11, refinements towards a real robot: the chosen acceleration instead of the
  maximum (7), uncertain position (8), actuation (9) and speed (10), and obstacles that change
  their velocity between two decisions of the robot (11).
- Model 12, several obstacles at once.
- Models 13 and 14, navigation: reaching a waypoint, and crossing an intersection.

This file writes the models as simple time-triggered models of `CPSLib.Stdlib.Models`, the same
models as the programs of `Direct/Model.lean`, and explains each idea where its model uses it. The
robot, the clearance margins, the sensors, the environment of the tracked obstacles, the tests of
the intersection controller and the refined obstacle of Model 5 are in
`CPSLib.Examples.IJRR17.Defs`, to be consulted for their definitions.

How the models write the paper's programs, none of which changes the runs:
- Models 1 to 4 and 7 to 11 are one generic loop, `dynamicWindow`, instantiated with an
  acceleration choice, a clearance and a sensor.
- Actuation (Model 9): the program applies the actuator's fraction after the decision; here the
  environment sets it before the decision, as part of the context. The controller does not read
  the context, so its decisions are the same.
- Sensing (Models 8 and 10): the program measures before every decision; here only before a new
  curve. Braking and staying stopped do not read the measurement.
- The initial obstacle velocity is bounded by `Vobs` by its type. In the program the initial
  velocity is replaced before any motion, so it matters only for a claim that reads it.
- Model 2: the obstacle chooses a velocity of speed at most `0`, which is `0`.
- Model 11: the program chooses the obstacle's velocities after the robot's decision, in a loop
  that may run zero times, so that a cycle may have no motion. Here the first velocity is chosen
  before the decision, and every cycle has a first segment, which may last no time.
- The refined obstacle of Model 5 stays the program `obstacleProg` of `Defs`: it occurs only in
  the statement of passive-friendly safety. As a model its controller would not be total: no
  acceleration passes its test once the obstacle is faster than `Vobs + bObs * ε`.
-/

open CPSLib

namespace IJRR17.Structured

noncomputable section

/-!
## Model 1: Parametric Robot Controller

The robot is at `pos` and drives forward with `speed` along its heading `dir`, a unit vector. It
turns with angular velocity `ω`. On a circle of signed radius `r` the two are related by
`r * ω = speed`; while the robot accelerates by `a`, its angular velocity changes by `a / r`, so
the robot stays on its circle. The model chooses the radius, not the circle's center.

At every decision the robot has three options. It may always brake by `b`. It may stay where it is
if it is stopped. It may take a new curve, with angular velocity at most `Ω` in absolute value,
only if a clearance test passes: the distance it needs to react and then stop (`margin`) is
shorter than its distance to the obstacle. Model 1 leaves open the clearance, the acceleration of a
new curve (`drive`), and how the robot measures its position and speed (`sense`). Later models fill
them in.

The robot checks against one obstacle point, which the model chooses without restriction. Safety
must hold for every choice, so also for the closest point of the nearest obstacle: the model
needs no search for the nearest obstacle. The test measures distance with the maximum norm
`infNorm`, the paper's `‖·‖∞`, which is never larger than the Euclidean distance, so the test is
conservative. (see Section 6.1.1, Model 1)
-/

/-! ### The plant -/

/-- The robot and the obstacle point it tracks.
- `pos`, `dir`: position and heading in the plane.
- `speed`: speed along `dir`.
- `ω`: angular velocity, `ω > 0` means turning left.
- `posObs`: position of the tracked obstacle point. -/
structure Scene where
  pos : Vec2
  dir : Vec2
  speed : ℝ
  ω : ℝ
  posObs : Vec2
  deriving ODEState

/-- What the environment sets for a cycle.
- `vObs`: the obstacle's velocity, of speed at most `Vobs`. (see Eq. (22))
- `δa`: the fraction of the commanded acceleration that the actuator delivers, in `[Δa, 1]`.
  (see Eq. (49)) -/
structure Disturbance (Vobs Δa : ℝ) where
  vObs : Vec2
  δa : ℝ
  vObs_le : ‖vObs‖ ≤ Vobs
  δa_mem : Δa ≤ δa ∧ δa ≤ 1

/-- The robot's decision, the paper's `(a, ω, r, o)`.
- `a`: commanded acceleration.
- `ω`, `r`: angular velocity and signed radius of the curve; a new curve has `r * ω = speed`.
- `posObs`: the obstacle point the decision was checked against. -/
structure Command where
  a : ℝ
  ω : ℝ
  r : ℝ
  posObs : Vec2

/-- Joint motion of the robot on a curve of radius `r` with acceleration `a` and of the obstacle
with velocity `vObs`. (see Eq. (24)) -/
def sceneODE (a r : ℝ) (vObs : Vec2) : Scene → Scene
  | { dir, speed, ω, .. } =>
    { pos := speed • dir
      dir := ω • perp dir
      speed := a
      ω := a / r
      posObs := vObs }

/-- The robot drives with the acceleration the actuator delivers, and never backwards. -/
def robotPlant (Vobs Δa : ℝ) : Plant Scene Command (Disturbance Vobs Δa) where
  dynamics d c := sceneODE (d.δa * c.a) c.r d.vObs
  domain _ s := 0 ≤ s.speed

/-! ### The controller -/

/-- Model 1: brake on the current curve, remain stopped without turning, or measure the robot and
take a new curve with an acceleration from `drive` whose clearance `margin speedMeas a` fits
between the measured position and some obstacle point. (see Model 1, Eqs. (1)--(5)) -/
def robotController (b Ω : ℝ) (drive : SetM ℝ) (margin : ℝ → ℝ → ℝ)
    (sense : Vec2 → ℝ → SetM (Vec2 × ℝ)) (c : Command) (s : Scene) : SetM Command :=
  let { pos, speed, ω, posObs, .. } := s
  -- Brake on the current curve.
  (do
    return { a := -b, ω, r := c.r, posObs })
    <|>
  -- Remain stopped, without turning.
  (do
    unless speed = 0 do abort
    return { a := 0, ω := 0, r := c.r, posObs })
    <|>
  -- Measure, then choose an acceleration and a new curve that leave enough clearance.
  (do
    let (posMeas, speedMeas) ← sense pos speed
    let a ← drive
    let ω ← chooseFrom {ω : ℝ | -Ω ≤ ω ∧ ω ≤ Ω}
    let r ← chooseFrom {r : ℝ | r ≠ 0 ∧ r * ω = speed}
    let posObs ← choose Vec2
    unless margin speedMeas a < infNorm (posMeas - posObs) do abort
    return { a, ω, r, posObs })

/-- The robot starts the flow with the angular velocity it chose, and tracks the obstacle point
it checked. -/
def adopt : Command → Scene → Scene
  | { ω, posObs, .. }, s => { s with ω, posObs }

/-! ### The control loop -/

/-- The dynamic-window loop: in every cycle the environment sets the obstacle's velocity and the
actuator's fraction, the robot decides with `robotController`, and both move for at most `ε`. -/
def dynamicWindow (b Ω Vobs Δa : ℝ) (ε : PosReal) (drive : SetM ℝ) (margin : ℝ → ℝ → ℝ)
    (sense : Vec2 → ℝ → SetM (Vec2 × ℝ)) : SimpleTimeTriggeredModel (robotPlant Vobs Δa) where
  period := ε
  environment _ _ := choose (Disturbance Vobs Δa)
  controller _ c s _ := robotController b Ω drive margin sense c s
  reset _ := adopt

/-- Exact measurement of position and speed. -/
def exact (pos : Vec2) (speed : ℝ) : SetM (Vec2 × ℝ) := pure (pos, speed)

#show_hp dynamicWindow

/-!
## Model 2: Static Safety

The obstacles stand still, and a new curve always accelerates by the maximum `A`. The worst case
until the next decision is that the robot accelerates by `A` for the whole period `ε`, and only
then brakes by `b`. The clearance `stoppingMargin A b 0 ε speed` is the distance it covers in that
time: its braking distance at its current speed, `speed ^ 2 / (2 * b)`, plus what accelerating for
`ε` adds. Static safety asks that the robot never reaches the obstacle point. (see Section 6.1)
-/

/-- Model 2, static safety: the obstacle stands still, and a new curve accelerates at `A` with the
static clearance. (see Model 2, archive Theorem 1) -/
def staticSafety (A b Ω : ℝ) (ε : PosReal) :=
  dynamicWindow
    (b := b)
    (Ω := Ω)
    (Vobs := 0)
    (Δa := 1)
    (ε := ε)
    (drive := pure A)
    (margin := fun speed _ => stoppingMargin A b 0 ε speed)
    (sense := exact)

/-!
## Model 3: Passive Safety

Obstacles now move: in every cycle the environment chooses an obstacle velocity of speed at most
`Vobs`, kept until the next decision. The clearance adds the distance an obstacle can cover while
the robot accelerates for `ε` and then brakes to a stop. The robot cannot keep an obstacle from
running into it while it stands still, so the property is passive safety: whenever the robot
drives, it is apart from the obstacle. (see Section 6.2)
-/

/-- Model 3, passive safety: obstacles move with speed at most `Vobs`. (see Model 3, archive
Theorem 2) -/
def passiveSafety (A b Vobs Ω : ℝ) (ε : PosReal) :=
  dynamicWindow
    (b := b)
    (Ω := Ω)
    (Vobs := Vobs)
    (Δa := 1)
    (ε := ε)
    (drive := pure A)
    (margin := fun speed _ => stoppingMargin A b Vobs ε speed)
    (sense := exact)

/-!
## Models 4 and 5: Passive-Friendly Safety

Passive safety lets the robot stop right in front of an obstacle, too late for the obstacle to
stop. Passive-friendly safety leaves the obstacle room as well. After the robot has stopped, an
obstacle reacts within `τ` and then brakes by at least `bObs`, covering at most
`friendlyMargin bObs τ Vobs`, which is `τ * Vobs + Vobs ^ 2 / (2 * bObs)`. The robot adds this
distance to its clearance.

The property says that whenever the robot drives, it is farther from the obstacle than this
distance, and that from such a distance the obstacle can indeed stop without a collision. Model 5
describes the obstacle's stopping: the refined obstacle `obstacleProg` of `Defs` keeps its
direction and chooses accelerations of at least `-bObs`. Model 5 occurs only in this property, so
it stays a program. (see Section 6.3)
-/

/-- Model 4, passive-friendly safety: the clearance also leaves the obstacle room to react and
brake. (see Model 4, archive Theorem 3) -/
def passiveFriendlySafety (A b bObs τ Vobs Ω : ℝ) (ε : PosReal) :=
  dynamicWindow
    (b := b)
    (Ω := Ω)
    (Vobs := Vobs)
    (Δa := 1)
    (ε := ε)
    (drive := pure A)
    (margin := fun speed _ => stoppingMargin A b Vobs ε speed + friendlyMargin bObs τ Vobs)
    (sense := exact)

/-!
## Model 6: Passive Orientation Safety

The robot may see only part of its surroundings: `γ / 2` to either side of its heading. It cannot
avoid what it cannot see. A vehicle approaching unseen from behind may hit it, and avoiding that
is the other vehicle's responsibility. Passive orientation safety therefore protects only against
the obstacles the robot could see.

The robot still may not drive blindly into the region it cannot see. When it takes a new curve, it
must be able to stop before the curve leaves the region it saw at that moment. On a circle of
radius `|r|` the robot reaches the edge of that region after turning by `γ`, so the visible arc is
`γ * |r|`, and the robot's stopping distance must be shorter. Against a visible obstacle point the
usual clearance applies as well.

The state records the angular progress `β` on the current curve (`β' = ω`, starting at `0`), and
the decision records whether the obstacle point was visible when the curve was chosen. The
property: while the robot drives, it is apart from the obstacle point, or the point was invisible
and the robot has not yet turned out of the region it saw (`|β| < γ`). (see Section 6.4)
-/

/-- The scene with the angular progress `β` on the current curve. -/
structure OrientationScene where
  pos : Vec2
  dir : Vec2
  speed : ℝ
  ω : ℝ
  posObs : Vec2
  β : ℝ
  deriving ODEState

/-- The decision, with the angular progress it starts from and whether the obstacle point was
visible when the curve was chosen. -/
structure OrientationCommand extends Command where
  β : ℝ
  visible : Bool

/-- Joint motion with angular progress: `β' = ω`. (see Eq. (40)) -/
def orientationODE (a r : ℝ) (vObs : Vec2) : OrientationScene → OrientationScene
  | { dir, speed, ω, .. } =>
    { pos := speed • dir
      dir := ω • perp dir
      speed := a
      ω := a / r
      posObs := vObs
      β := ω }

/-- The robot and the obstacle with angular progress. Actuation is exact. -/
def orientationPlant (Vobs : ℝ) :
    Plant OrientationScene OrientationCommand (Disturbance Vobs 1) where
  dynamics d c := orientationODE (d.δa * c.a) c.r d.vObs
  domain _ s := 0 ≤ s.speed

/-- Brake, remain stopped, or take a new curve with enough visible arc to stop; against a visible
obstacle point the curve also needs the usual clearance. (see Model 6, Eqs. (37)--(39)) -/
def orientationController (A b Vobs Ω γ : ℝ) (ε : PosReal) (c : OrientationCommand)
    (s : OrientationScene) : SetM OrientationCommand :=
  let { pos, speed, ω, posObs, β, .. } := s
  -- Brake on the current curve.
  (do
    return { a := -b, ω, r := c.r, posObs, β, visible := c.visible })
    <|>
  -- Remain stopped, without turning.
  (do
    unless speed = 0 do abort
    return { a := 0, ω := 0, r := c.r, posObs, β, visible := c.visible })
    <|>
  -- Choose a new curve with enough clearance and visible arc.
  (do
    let visible ← choose Bool
    let ω ← chooseFrom {ω : ℝ | -Ω ≤ ω ∧ ω ≤ Ω}
    let r ← chooseFrom {r : ℝ | r ≠ 0 ∧ r * ω = speed}
    let posObs ← choose Vec2
    if visible then
      unless stoppingMargin A b Vobs ε speed < infNorm (pos - posObs) do abort
    unless stoppingMargin A b 0 ε speed < γ * |r| do abort
    return { a := A, ω, r, posObs, β := 0, visible })

/-- Model 6: a new curve starts its angular progress at `0`. (see Model 6, archive Theorem 4) -/
def passiveOrientationSafety (A b Vobs Ω γ : ℝ) (ε : PosReal) :
    SimpleTimeTriggeredModel (orientationPlant Vobs) where
  period := ε
  environment _ _ := choose (Disturbance Vobs 1)
  controller _ c s _ := orientationController A b Vobs Ω γ ε c s
  reset _ c s := { s with ω := c.ω, posObs := c.posObs, β := c.β }

/-!
## Model 7: Actual Acceleration

Until now a new curve always accelerated by `A`, and the clearance assumed this maximum. Now the
robot chooses any acceleration in `[-b, A]` and checks the clearance of that choice
(`actualMargin`). If the chosen acceleration stops the robot before `ε`, the clearance counts only
the distance until it stops. (see Section 7.1)
-/

/-- Model 7, actual acceleration: a new curve chooses an acceleration in `[-b, A]` and checks the
clearance of that acceleration. (see Model 7, archive Theorem 5) -/
def actualAcceleration (A b Vobs Ω : ℝ) (ε : PosReal) :=
  dynamicWindow
    (b := b)
    (Ω := Ω)
    (Vobs := Vobs)
    (Δa := 1)
    (ε := ε)
    (drive := chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ A})
    (margin := fun speed a => actualMargin b Vobs ε speed a)
    (sense := exact)

/-!
## Model 8: Location Uncertainty

The robot knows its position only by measurement, which may be off by up to `Δp`. It tests the
clearance from the measured position and adds `Δp` to the clearance. (see Section 7.2)
-/

/-- Model 8, location uncertainty: the measured position is within `Δp` of the actual one.
(see Model 8, archive Theorem 6) -/
def locationUncertainty (A b Vobs Ω Δp : ℝ) (ε : PosReal) :=
  dynamicWindow
    (b := b)
    (Ω := Ω)
    (Vobs := Vobs)
    (Δa := 1)
    (ε := ε)
    (drive := pure A)
    (margin := fun speed _ => stoppingMargin A b Vobs ε speed + Δp)
    (sense := locate Δp)

/-!
## Model 9: Actuator Uncertainty

The actuator delivers only a fraction `δa` in `[Δa, 1]` of the commanded acceleration, with
`0 < Δa`. Braking by `b` may then brake only by `b * Δa`, and the clearance uses this guaranteed
braking. (see Section 7.2)
-/

/-- Model 9, actuator uncertainty: the actuator delivers a fraction in `[Δa, 1]` of the commanded
acceleration, and the clearance uses the guaranteed braking `b * Δa`. (see Model 9, archive
Theorem 7) -/
def actuatorUncertainty (A b Vobs Ω Δa : ℝ) (ε : PosReal) :=
  dynamicWindow
    (b := b)
    (Ω := Ω)
    (Vobs := Vobs)
    (Δa := Δa)
    (ε := ε)
    (drive := pure A)
    (margin := fun speed _ => stoppingMargin A (b * Δa) Vobs ε speed)
    (sense := exact)

/-!
## Model 10: Velocity Uncertainty

The robot knows its speed only by measurement, which may be off by up to `Δs`. The clearance uses
the largest speed consistent with the measurement, `speedMeas + Δs`. The robot still moves with its
actual speed. (see Section 7.2)
-/

/-- Model 10, velocity uncertainty: the clearance uses an upper estimate of the speed. Staying
stopped reads the true speed, as in the paper. (see Model 10, archive Theorem 8) -/
def velocityUncertainty (A b Vobs Ω Δs : ℝ) (ε : PosReal) :=
  dynamicWindow
    (b := b)
    (Ω := Ω)
    (Vobs := Vobs)
    (Δa := 1)
    (ε := ε)
    (drive := pure A)
    (margin := fun speed _ => stoppingMargin A b Vobs ε speed)
    (sense := sense Δs)

/-!
## Model 11: Asynchronous Obstacle Control

Obstacles need not wait for the robot: they may change their velocity several times between two
decisions of the robot. The robot keeps its acceleration and curve meanwhile, and a shared clock
limits all segments together to `ε`. (see Section 7.3)
-/

/-- Model 11: Model 3, where the obstacle may change its velocity during a flow. The flow goes on
under the robot's decision, on the same clock, so all segments together last at most `ε`.
(see Model 11, Eq. (54), archive Theorem 9) -/
def asynchronous (A b Vobs Ω : ℝ) (ε : PosReal) : SimpleTimeTriggeredModel (robotPlant Vobs 1) :=
  { passiveSafety A b Vobs Ω ε with
    interrupt _ _ _ := choose (Disturbance Vobs 1) }

#show_hp asynchronous

/-!
## Model 12: Multiple Tracked Obstacles

The robot tracks a set of obstacles `obsIds`, each with its own position, velocity and speed bound
`Vobs i`. A new curve must pass the clearance test against every tracked obstacle, and all tracked
obstacles move together with the robot. Passive safety then holds for each of them.
(see Section 7.4; not in the archive)
-/

/-- The robot's decision without an obstacle point: every tracked obstacle is checked. -/
structure NobsCommand where
  a : ℝ
  ω : ℝ
  r : ℝ

/-- Robot motion on a curve. (see Eq. (58)) -/
def robotODE (a r : ℝ) : Robot → Robot
  | { dir, speed, ω, .. } =>
    { pos := speed • dir
      dir := ω • perp dir
      speed := a
      ω := a / r }

/-- The robot and the tracked obstacles `obsIds`, which move with the velocities in the context;
the other obstacles stand still. -/
def nobsPlant (obsIds : Set Obstacle) :
    Plant (Robot × (Obstacle → Vec2)) NobsCommand (Obstacle → Vec2)
      ((Robot → Robot) × (Set Obstacle × ((Obstacle → Vec2) → (Obstacle → Vec2)))) where
  dynamics vObs c := (robotODE c.a c.r, (obsIds, fun _ => vObs))
  domain _ := fun (robot, _) => 0 ≤ robot.speed

/-- Brake, remain stopped, or choose an acceleration in `[-b, A]` and a curve whose clearance fits
for every tracked obstacle. (see Eq. (55)) -/
def nobsController (A b Ω : ℝ) (ε : PosReal) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (c : NobsCommand) (s : Robot × (Obstacle → Vec2)) : SetM NobsCommand :=
  let ({ pos, speed, ω, .. }, posObs) := s
  -- Brake on the current curve.
  (do
    return { a := -b, ω, r := c.r })
    <|>
  -- Remain stopped, without turning.
  (do
    unless speed = 0 do abort
    return { a := 0, ω := 0, r := c.r })
    <|>
  -- Choose a new curve with enough clearance for every tracked obstacle.
  (do
    let a ← chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ A}
    let ω ← chooseFrom {ω : ℝ | -Ω ≤ ω ∧ ω ≤ Ω}
    let r ← chooseFrom {r : ℝ | r ≠ 0 ∧ r * ω = speed}
    ensure (∀ i ∈ obsIds, actualMargin b (Vobs i) ε speed a < infNorm (pos - posObs i))
    return { a, ω, r })

/-- Model 12: the environment changes the velocities of tracked obstacles (`ctrl_obstacles`), the
robot decides, and all move for at most `ε`. (see Model 12, Eqs. (55)--(58)) -/
def multipleObstacles (A b Ω : ℝ) (ε : PosReal) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ) :
    SimpleTimeTriggeredModel (nobsPlant obsIds) where
  period := ε
  environment vObs _ := ctrl_obstacles obsIds Vobs vObs
  controller _ c s _ := nobsController A b Ω ε obsIds Vobs c s
  reset _ c := fun (robot, posObs) => ({ robot with ω := c.ω }, posObs)

/-!
## Model 13: Waypoint Navigation

Navigation asks more than avoiding obstacles: the robot should also get somewhere. On a straight
path, the robot should reach the region around the waypoint `g`, from `g - Δg` to `g + Δg`, at a
speed of at most `Vg`, without overshooting its far boundary. It may brake, stay stopped,
accelerate fully if it can still stop before the far boundary without exceeding `Vg`, or, before
the region, choose any acceleration that keeps its speed at most `Vg`. Safety is that the robot
never passes the far boundary; that it reaches the region is a claim of `Sanity/`.
(see Section 8.1)
-/

/-- Position and speed on a straight path. -/
structure Line where
  pos : ℝ
  speed : ℝ
  deriving ODEState

/-- Straight-line motion with the commanded acceleration, never backwards. -/
def linePlant : Plant Line ℝ where
  dynamics _ a s :=
    { pos := s.speed
      speed := a }
  domain _ s := 0 ≤ s.speed

/-- Brake, remain stopped, accelerate fully if there is room before `g + Δg` and the speed stays
below `Vg`, or choose an acceleration for the approach to the waypoint. (see Eqs. (64)--(67)) -/
def waypointController (A b g Δg Vg : ℝ) (ε : PosReal) (s : Line) : SetM ℝ :=
  let { pos, speed } := s
  -- Brake.
  (do
    return -b)
    <|>
  -- Remain stopped.
  (do
    unless speed = 0 do abort
    return 0)
    <|>
  -- Accelerate fully if there is enough room and the speed limit is respected.
  (do
    unless pos + stoppingMargin A b 0 ε speed < g + Δg ∧ speed + A * ε ≤ Vg do abort
    return A)
    <|>
  -- Choose an acceleration within the approach-speed and actuator bounds.
  (do
    unless pos ≤ g - Δg ∧ speed ≤ Vg do abort
    let a ← chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ (Vg - speed) / ε ∧ a ≤ A}
    return a)

/-- Model 13. (see Model 13, Eqs. (63)--(68)) -/
def waypoint (A b g Δg Vg : ℝ) (ε : PosReal) : SimpleTimeTriggeredModel linePlant where
  period := ε
  controller _ _ s _ := waypointController A b g Δg Vg ε s

/-!
## Model 14: Intersection Navigation

The robot and an obstacle approach an intersection on two straight paths that cross at `0`. The
obstacle drives at least at `Vmin`, with accelerations in `[-b, A]`. Once either has passed the
intersection, the robot may drive freely. Before that, it crosses ahead of the obstacle if it can:
it accelerates if accelerating gets it across before the obstacle arrives (`PassFaster`), and
coasts if coasting does (`PassCoast`). Otherwise it brakes, stays stopped, or accelerates fully
only if it can still stop before the intersection. The tests are tried in this order. Safety is
that the robot and the obstacle are never at the intersection together. (see Section 8.2)
-/

/-- The robot and the obstacle on their straight paths, which cross at `0`. -/
structure Crossing where
  pos : ℝ
  speed : ℝ
  posObs : ℝ
  vObs : ℝ
  deriving ODEState

/-- The obstacle's acceleration for a cycle, within the robot's bounds `[-b, A]`. -/
structure ObstacleAccel (A b : ℝ) where
  aObs : ℝ
  aObs_mem : -b ≤ aObs ∧ aObs ≤ A

/-- The robot and the obstacle on their paths: the robot never backwards, the obstacle at least
at speed `Vmin`. -/
def crossingPlant (A b Vmin : ℝ) :
    Plant Crossing ℝ (ObstacleAccel A b) where
  dynamics o a s :=
    { pos := s.speed
      speed := a
      posObs := s.vObs
      vObs := o.aObs }
  domain _ s := 0 ≤ s.speed ∧ Vmin ≤ s.vObs

/-- After either vehicle has passed the intersection, choose any acceleration in `[-b, A]`.
Otherwise try the accelerating and the coasting crossing test, in this order, and fall back to
braking, remaining stopped, or accelerating fully if the robot can still stop before the
intersection. (see Eq. (72) and archive Theorem 12) -/
def crossingController (A b Vmin : ℝ) (ε : PosReal) (s : Crossing) : SetM ℝ := do
  let { pos, speed, posObs, vObs } := s
  if AfterX pos posObs then
    let a ← chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ A}
    return a
  else if PassFaster A Vmin ε pos speed posObs vObs then
    let a ← chooseFrom {a : ℝ | 0 ≤ a ∧ a ≤ A}
    return a
  else if PassCoast Vmin pos speed posObs then
    return 0
  else
    (do
      return -b)
      <|>
    (do
      unless speed = 0 do abort
      return 0)
      <|>
    (do
      unless pos + stoppingMargin A b 0 ε speed < 0 do abort
      return A)

/-- Model 14: the environment sets the obstacle's acceleration, the robot decides, and both move
for at most `ε`. The parameter facts are arguments: with them every branch has an answer.
(see Model 14, Eqs. (70)--(75)) -/
def intersection (A b Vmin : ℝ) (ε : PosReal) (hA : 0 < A) (hb : 0 < b) :
    SimpleTimeTriggeredModel (crossingPlant A b Vmin) where
  period := ε
  environment _ _ := choose (ObstacleAccel A b)
  controller _ _ s _ := crossingController A b Vmin ε s

end

end IJRR17.Structured
