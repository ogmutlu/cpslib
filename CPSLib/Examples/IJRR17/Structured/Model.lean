import CPSLib.Examples.IJRR17.Defs
import CPSLib.Stdlib.Models
import CPSLib.Tactic.ShowHP

/-!
# Ground-Robot Obstacle Avoidance and Navigation (IJRR17): the models as hybrid models

The paper's models as simple time-triggered models of `CPSLib.Stdlib.Models`: a decision at least
every `ε`. The robot, the clearance margins, the sensors and the environment of the tracked
obstacles are those of `CPSLib.Examples.IJRR17.Defs`; only the control loop differs from the
programs of `Direct/Model.lean`.

- The state that evolves is a `Scene`: the robot's position, heading, speed and angular velocity,
  and the position of the obstacle point the robot checked last.
- The context is a `Disturbance`, what the environment sets for a cycle: the obstacle's velocity,
  of speed at most `Vobs`, and the fraction `δa ∈ [Δa, 1]` of the commanded acceleration that the
  actuator delivers. With `Vobs = 0` the obstacle stands still (Model 2); with `Δa = 1` actuation
  is exact (all models but Model 9). The bounds are part of the type, so the environment can
  always keep its choice (`environment_stays`).
- The command is the paper's control output `(a, ω, r, o)`: the acceleration, the angular velocity
  and radius of the curve, and the obstacle point checked. The reset (`adopt`) sets the robot's
  angular velocity and the tracked obstacle point to the ones chosen.
- `robotController` is Model 1: brake, stay stopped, or take a new curve that passes the clearance
  test. It measures the robot only in the new-curve branch, the only one that reads the
  measurement, so braking is always available whatever the sensor.
- `dynamicWindow` is the loop of Models 2--4 and 7--10, which instantiate it. Model 11 adds
  interrupts to Model 3. Models 6, 12, 13 and 14 have their own state.

Differences from the paper's programs (`Direct/Model.lean`), none of which changes the runs:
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

/-! ## The plant -/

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
def robotPlant (Vobs Δa : ℝ) : Plant (Disturbance Vobs Δa) Scene Command where
  dynamics d c := sceneODE (d.δa * c.a) c.r d.vObs
  domain _ s := 0 ≤ s.speed

/-! ## The controller -/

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

/-! ## The control loop -/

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

/-! ## Models 2--4 and 7--10 -/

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

/-! ## Model 11: asynchronous obstacle control -/

/-- Model 11: Model 3, where the obstacle may change its velocity during a flow. The flow goes on
under the robot's decision, on the same clock, so all segments together last at most `ε`.
(see Model 11, Eq. (54), archive Theorem 9) -/
def asynchronous (A b Vobs Ω : ℝ) (ε : PosReal) : SimpleTimeTriggeredModel (robotPlant Vobs 1) :=
  { passiveSafety A b Vobs Ω ε with
    interrupt _ _ _ := choose (Disturbance Vobs 1) }

#show_hp asynchronous

/-! ## Model 6: passive orientation safety -/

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
    Plant (Disturbance Vobs 1) OrientationScene OrientationCommand where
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

/-! ## Model 12: multiple tracked obstacles -/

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
    Plant (Obstacle → Vec2) (Robot × (Obstacle → Vec2)) NobsCommand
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

/-! ## Model 13: waypoint navigation -/

/-- Position and speed on a straight path. -/
structure Line where
  pos : ℝ
  speed : ℝ
  deriving ODEState

/-- Straight-line motion with the commanded acceleration, never backwards. -/
def linePlant : Plant Unit Line ℝ where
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

/-! ## Model 14: intersection navigation -/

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
    Plant (ObstacleAccel A b) Crossing ℝ where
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
