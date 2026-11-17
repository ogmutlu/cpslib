import CPSLib.Examples.IJRR17.Model

/-!
# Additional IJRR17 Robot Models

The imperfect-trajectory and instantaneous-velocity variants support the archive
corollaries. Model 12 tracks multiple obstacles and supports the Theorem 10 audit
and the safety theorem with explicit initial obstacle-velocity bounds.
-/

open CPSLib

namespace IJRR17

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
See `IJRR17.dwss_imperfect_safe` in `CPSLib.Examples.IJRR17.Extra.Challenge`.
-/
def dwss_imperfect (A b Ω ε Δd : ℝ) (p d o : Vec2) (s ω r : ℝ) :=
  dynamicWindow b Ω ε (pure 0) (pure A) (fun p o s _ => ImperfectSafe A b ε Δd p o s)
    (fun p s => pure (p, s)) (fun a => pure a) p d o 0 s ω r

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
See `IJRR17.dwss_imperfect_no_div_safe` in `CPSLib.Examples.IJRR17.Extra.Challenge`.
-/
def dwss_imperfect_no_div (A b Ω ε Δd : ℝ) (p d o : Vec2) (s ω r : ℝ) :=
  dynamicWindow b Ω ε (pure 0) (pure A) (fun p o s _ => ImperfectSafeNoDiv A b ε Δd p o s)
    (fun p s => pure (p, s)) (fun a => pure a) p d o 0 s ω r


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
    ensure (Curve s ω r ∧ VelocitySafe V ε p o s)
    return (s, ω, r, o))

/--
Repeated obstacle control and instantaneous robot velocity choices, followed by motion.
Using `motion 0` keeps the selected speed and angular velocity fixed in each phase.
See `IJRR17.dwps_velocity_safe` in `CPSLib.Examples.IJRR17.Extra.Challenge`.
-/
def dwps_velocity (V Ω ε : ℝ) (p d o v : Vec2) (s ω r : ℝ) : SetM Result := do
  let mut (p, d, o, s, ω, r, v) := (p, d, o, s, ω, r, v)
  let n ← choose ℕ
  for _ in [:n] do
    v ← ctrl_obs V
    let (s_new, ω_new, r_new, o_new) ← velocityRobotControl V Ω ε p o s ω r
    s := s_new
    ω := ω_new
    r := r_new
    o := o_new
    (p, d, o, s, ω) ← dyn ε 0 r v p d o s ω
  return { posdirobsspeedaclectiontion, d, o, s, ω, r, v }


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
def velocityOrientationControl (V ε γ : ℝ) (p o : Vec2) (_s ω r β visible : ℝ) :=
  (pure (0, 0, r, o, β, visible)) <|> (do
    let s ← choose ℝ
    let r ← choose ℝ
    ensure (r ≠ 0)
    let o ← choose Vec2
    let visible ← choose ℝ
    ensure (0 < visible → VelocitySafe V ε p o s)
    ensure (ε * s < γ * |r|)
    return (s, ω, r, o, 0, visible))

/--
Repeated obstacle control, instantaneous orientation-aware velocity choices, and motion.
Each iteration resets the clock and establishes `ω * r = s` before evolving.
See `IJRR17.dwpos_velocity_safe` in `CPSLib.Examples.IJRR17.Extra.Challenge`.
-/
def dwpos_velocity (V ε γ : ℝ) (p d o v : Vec2) (s ω r β visible : ℝ) : SetM OrientationResult := do
  let mut (p, d, o, s, ω, r, v, β, visible) := (p, d, o, s, ω, r, v, β, visible)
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
    let (res, _t) ← evolve (orientationMotion 0 r v, timeODE) (orientationDomain ε)
      ((p, d, o, s, ω, β), 0)
    (p, d, o, s, ω, β) := res
  return { posdirobsspeedaclectiontion, d, o, s, ω, r, v, β, visible }


/-!
## Model 12: Multiple Tracked Obstacles

The robot now tracks a set of obstacle identities, each with its own position,
velocity, and speed bound. Its chosen acceleration must pass the clearance test for
every active obstacle. A quantified ODE evolves their positions alongside the robot
for a common duration. (see Section 7.4, Model 12)
-/

/--
Natural-number labels and an arbitrary active set represent finite as well
as countably infinite obstacle populations. No finite enumeration is assumed.
-/
abbrev Obstacle := ℕ

/--
The robot state and the position and velocity of each tracked obstacle.
The active set is supplied to the program separately.
-/
structure NobsResult where
  p : Vec2
  d : Vec2
  o : Obstacle → Vec2
  s : ℝ
  ω : ℝ
  r : ℝ
  v : Obstacle → Vec2

/--
Equation (56): any finite number of active obstacles may update velocity.
An obstacle's position is never reselected. Unselected velocities retain their
previous values, including when the chosen number of updates is zero.
-/
def ctrl_o_nobs (O : Set Obstacle) (V : Obstacle → ℝ) (v : Obstacle → Vec2) := do
  let mut v := v
  let n ← choose ℕ
  for _ in [:n] do
    let i ← chooseFrom O
    let vi ← choose Vec2
    ensure (‖vi‖ ≤ V i)
    v := Function.update v i vi
  return v

/--
Equation (57): the actual-acceleration clearance for every tracked obstacle.
-/
@[reducible]
def SafeNobs (b ε : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ)
    (p : Vec2) (o : Obstacle → Vec2) (s a : ℝ) : Prop :=
  ∀ i ∈ O, actualMargin b (V i) ε s a < infNorm (p - o i)

/--
Equation (55), specializing the parametric robot controller to tracked
positions: unlike the summary-obstacle models, there is no `o := *` assignment.
-/
def ctrl_r_nobs (A b Ω ε : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ)
    (p : Vec2) (o : Obstacle → Vec2) (s ω r : ℝ) : SetM (ℝ × ℝ × ℝ) :=
  (pure (-b, ω, r))
    <|>
  (do
    ensure (s = 0)
    return (0, 0, r))
    <|>
  (do
    let a ← driveActual A b
    let ω ← choose ℝ
    ensure (-Ω ≤ ω ∧ ω ≤ Ω)
    let r ← choose ℝ
    ensure (Curve s ω r ∧ SafeNobs b ε O V p o s a)
    return (a, ω, r))

/--
Robot part of printed (58). Its negative angular sign is retained literally;
earlier journal models and the KeYmaera X archive use a positive sign instead.
-/
def robotMotionNobs (a r : ℝ) : Vec2 × Vec2 × ℝ × ℝ → Vec2 × Vec2 × ℝ × ℝ :=
  fun (_p, d, s, ω) => (s • d, (-ω) • perp d, a, a / r)

/--
Obstacle part of (58): coordinatewise evolution of every active position.
This QODE needs no norm on the infinite collection of obstacle positions.
-/
def obstaclesMotionNobs (O : Set Obstacle) (v : Obstacle → Vec2) :
    Set Obstacle × ((Obstacle → Vec2) → (Obstacle → Vec2)) :=
  (O, fun _o => v)

/--
The shared clock stays at most `ε` and robot speed remains nonnegative.
-/
def nobsDomain (ε : ℝ) :
    ((Vec2 × Vec2 × ℝ × ℝ) × (Obstacle → Vec2)) × ℝ → Prop :=
  fun (((_p, _d, s, _ω), _o), t) => 0 ≤ s ∧ t ≤ ε

/--
One shared physical duration for the robot ODE, all active obstacle QODE
coordinates, and clock. Inactive coordinates are not constrained by the QODE.
-/
def dyn_nobs (ε a r : ℝ) (O : Set Obstacle) (v : Obstacle → Vec2)
    (p d : Vec2) (o : Obstacle → Vec2) (s ω : ℝ) := do
  let (((p, d, s, ω), o), _t) ← evolve
    ((robotMotionNobs a r, obstaclesMotionNobs O v), timeODE) (nobsDomain ε)
    (((p, d, s, ω), o), 0)
  return (p, d, o, s, ω)

/--
Model 12, equation (55). Returns `{ p, d, o, s, ω, r, v }`, with total
position/velocity functions and the current radius. The printed initial state
(59) imposes no obstacle-velocity bound; no such bound is silently added here.
-/
def dwnobs (A b Ω ε : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ)
    (p d : Vec2) (o v : Obstacle → Vec2) (s ω r : ℝ) : SetM NobsResult := do
  let mut (p, d, o, s, ω, r, v) := (p, d, o, s, ω, r, v)
  let n ← choose ℕ
  for _ in [:n] do
    v ← ctrl_o_nobs O V v
    let (a, ω_new, r_new) ← ctrl_r_nobs A b Ω ε O V p o s ω r
    ω := ω_new
    r := r_new
    (p, d, o, s, ω) ← dyn_nobs ε a r O v p d o s ω
  return { p, d, o, s, ω, r, v }

end

end IJRR17
