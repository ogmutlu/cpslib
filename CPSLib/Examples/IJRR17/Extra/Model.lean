import CPSLib.Examples.IJRR17.Direct.Model

/-!
# Additional IJRR17 Robot Models

The imperfect-trajectory and instantaneous-velocity variants support the archive
corollaries. Theorem 10 uses Model 12 from the main model file.
-/

open CPSLib

namespace IJRR17.Direct

noncomputable section

/-!
## Corollaries 1.2--1.3: Imperfect Trajectories

If the direction vector does not have exactly unit length, the robot may travel
farther than its nominal speed suggests. These variants enlarge the clearance by
`1 + Δd`; the second writes the guard without division. (see Corollaries 1.2--1.3)
-/

/--
Holds when clearance exceeds the static-obstacle margin scaled by `1 + Δd`,
to account for uncertainty in the direction vector's length. (see Corollary 1.2)
-/
@[reducible]
def ImperfectSafe (A b ε Δd : ℝ) (p o : Vec2) (s : ℝ) : Prop :=
  (1 + Δd) * stoppingMargin A b 0 ε s < infNorm (p - o)

/--
Repeated static-obstacle control and motion with the enlarged trajectory margin.

See `IJRR17.Direct.dynamicWindowSS_imperfect_safe` in
`CPSLib.Examples.IJRR17.Extra.Challenge` for its safety claim.
-/
def dynamicWindowSS_imperfect (A b Ω ε Δd : ℝ) (robot : Robot) (o : Vec2) (r : ℝ) :=
  dynamicWindow b Ω ε (pure 0) (pure A) (fun p o s _ => ImperfectSafe A b ε Δd p o s)
    (fun p s => pure (p, s)) (fun a => pure a) robot o 0 r

/--
The imperfect-trajectory clearance guard written without division by `2 * b`.
Both reaction and stopping distances use the factor `1 + Δd`. (see Corollary 1.3)
-/
@[reducible]
def ImperfectSafeNoDiv (A b ε Δd : ℝ) (p o : Vec2) (s : ℝ) : Prop :=
  (1 + Δd) * s ^ 2 + (1 + Δd) * (A + b) * (A * ε ^ 2 + 2 * ε * s) <
    2 * b * infNorm (p - o)

/--
Repeated static-obstacle control and motion with the guard written without division.
Acceleration is chosen locally and the clock is reset for each physical phase.
The source's initial `ω = 0` and `r = 1` are retained in the challenge theorem.

See `IJRR17.Direct.dynamicWindowSS_imperfectNoDiv_safe` in
`CPSLib.Examples.IJRR17.Extra.Challenge` for its safety claim.
-/
def dynamicWindowSS_imperfectNoDiv (A b Ω ε Δd : ℝ) (robot : Robot) (o : Vec2) (r : ℝ) :=
  dynamicWindow b Ω ε (pure 0) (pure A) (fun p o s _ => ImperfectSafeNoDiv A b ε Δd p o s)
    (fun p s => pure (p, s)) (fun a => pure a) robot o 0 r


/-!
## Corollary 1.1: Instantaneous Velocity Control

This variant can set its speed directly, including stopping immediately. Its guard
therefore reserves only the distance traveled before the next control step.
(see Corollary 1.1)
-/

/--
Holds when clearance covers robot and obstacle travel for `ε` time units.
No braking distance is needed when the robot can stop instantly. (see Corollary 1.1)
-/
@[reducible]
def VelocitySafe (V ε : ℝ) (p o : Vec2) (s : ℝ) : Prop :=
  ε * (s + V) < infNorm (p - o)

/--
Either stop immediately or choose a nonnegative speed and a new curve that satisfy
the velocity-controlled clearance guard. Angular velocity is bounded by `Ω`.
-/
def velocityRobotControl (V Ω ε : ℝ) (p o : Vec2) (_s _ω r : ℝ) :=
  (pure (0, 0, r, o)) <|> (do
    let s ← choose ℝ
    ensure (0 ≤ s)
    let ω ← choose ℝ
    ensure (-Ω ≤ ω ∧ ω ≤ Ω)
    let r ← choose ℝ
    let o ← choose Vec2
    ensure (r ≠ 0 ∧ r * ω = s ∧ VelocitySafe V ε p o s)
    return (s, ω, r, o))

/--
Repeated obstacle control and instantaneous robot velocity choices, followed by motion.
Using `motion 0` keeps the selected speed and angular velocity fixed in each phase.

See `IJRR17.Direct.dynamicWindowPS_velocity_safe` in
`CPSLib.Examples.IJRR17.Extra.Challenge` for its safety claim.
-/
def dynamicWindowPS_velocity (V Ω ε : ℝ) (robot : Robot) (o v : Vec2) (r : ℝ) :
    SetM Result := do
  let mut (p, d, o, s, ω, r, v) := (robot.pos, robot.dir, o, robot.speed, robot.ω, r, v)
  let n ← choose ℕ
  for _ in [:n] do
    v ← ctrl_obs V
    let (s_new, ω_new, r_new, o_new) ← velocityRobotControl V Ω ε p o s ω r
    s := s_new
    ω := ω_new
    r := r_new
    o := o_new
    ((p, d, s, ω, o), _) ← evolve (motionODE 0 r v, timeODE) (domain ε) ((p, d, s, ω, o), 0)
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v }


/-!
## Corollary 2: Instantaneous Velocity Control with Limited Visibility

As with velocity-controlled passive safety, the robot chooses speed directly.
The visible-arc guard now covers travel during one control interval, without a
subsequent braking distance. (see Corollary 2)
-/

/--
Either stop immediately or choose a speed and radius with enough visible arc for
one control interval. A visible obstacle also requires the velocity clearance guard.
As in the archive, nonnegative speed is imposed by the evolution domain rather than
by this controller. (see Corollary 2)
-/
def velocityOrientationControl (V ε γ : ℝ) (p o : Vec2) (_s ω r β : ℝ) (visible : Bool) :=
  (pure (0, 0, r, o, β, visible)) <|> (do
    let s ← choose ℝ
    let r ← choose ℝ
    ensure (r ≠ 0)
    let o ← choose Vec2
    let visible ← choose Bool
    ensure (visible = true → VelocitySafe V ε p o s)
    ensure (ε * s < γ * |r|)
    return (s, ω, r, o, 0, visible))

/--
Repeated obstacle control, instantaneous orientation-aware velocity choices, and motion.
Each iteration resets the clock and establishes `ω * r = s` before evolving.

See `IJRR17.Direct.dynamicWindowPOS_velocity_safe` in
`CPSLib.Examples.IJRR17.Extra.Challenge` for its safety claim.
-/
def dynamicWindowPOS_velocity (V ε γ : ℝ) (robot : Robot) (o v : Vec2) (r β : ℝ)
    (visible : Bool) : SetM OrientationResult := do
  let mut (p, d, o, s, ω, r, v, β, visible) :=
    (robot.pos, robot.dir, o, robot.speed, robot.ω, r, v, β, visible)
  let n ← choose ℕ
  for _ in [:n] do
    v ← ctrl_obs V
    let (s_new, ω_new, r_new, o_new, β_new, visible_new) ←
      velocityOrientationControl V ε γ p o s ω r β visible
    s := s_new
    ω := ω_new
    r := r_new
    o := o_new
    β := β_new
    visible := visible_new
    ω ← choose ℝ
    ensure (ω * r = s)
    let (res, _t) ← evolve (orientationODE 0 r v, timeODE) (orientationDomain ε)
      ((p, d, o, s, ω, β), 0)
    (p, d, o, s, ω, β) := res
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v, β, visible }

end

end IJRR17.Direct
