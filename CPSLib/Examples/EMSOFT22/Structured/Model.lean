import CPSLib.Examples.EMSOFT22.Defs
import CPSLib.Stdlib.Models
import CPSLib.Tactic.ShowHP
import CPSLib.Tactic.DeriveState

/-!
# Verified Train Controllers (EMSOFT22): the controllers as hybrid models

A freight train runs along a track towards the end of its *movement authority* `e`,
the point beyond which it might collide with other trains. Overshooting `e` is a
safety violation, while stopping far short of it is inefficient. A train controller
must therefore decide when to start braking, accounting for everything that affects
the train's motion: track slope and curvature, resistance from the Davis equation,
and air brakes whose force builds up gradually as pressure propagates along the train.

The case study EMSOFT22 describes the train's motion at three levels:
- *physical*: the FRA equations, an ODE with all these forces,
- *abstract*: the same ODE with symbolic parameters and unspecified but bounded
  track maps, and
- *estimated*: simpler stopping-distance formulas that a controller can compute.

Each controller decides with an estimate, which may ignore some forces. The train,
however, always moves according to the abstract ODE with all forces. The safety
theorems are about this full motion.

The physical FRA equations are then an instance of the abstract ODE: its symbolic
accelerations are replaced by physical forces divided by the train's mass.

This file writes the five train controllers of EMSOFT22 as simple time-triggered models of
`CPSLib.Stdlib.Models`, and explains the idea behind each stopping distance where its controller
is defined. The formulas (the physics, the stopping distances, the FRA instantiation and the
assumptions) are in `CPSLib.Examples.EMSOFT22.Defs`, to be consulted for their definitions.

Differences from the paper's models (`Direct/Model.lean`):
- The air-brake and Taylor controllers run with Model 2's dynamics, not with Model 3's mode
  split, as in `air_brake_model2_safe` and `taylor_model2_safe` of `Direct/Challenge.lean`. The
  mode split is a proof device of the paper; Model 2 is the train's motion.
- A stopped train can hold (`.hold`). The paper assumes informally that a stopped train stays
  stopped. Without the decision a train standing before `e`, closer than its stopping distance
  at standstill, could only brake, and braking at `v = 0` has no flow of positive length: time
  could not pass, and no claim would be `Verified`, as it requires `Continues`.
-/

open CPSLib

namespace EMSOFT22.Structured

noncomputable section

/-!
## The plant

The train moves by the abstract ODE of Model 2 (Eq. (2)). Its position changes with its velocity,
and its velocity with the total acceleration `acceleration`: the locomotive acceleration `al`,
the air brakes `max ab abmax`, the slope and the curve of the track at the train's position, and
the Davis resistance `resistance`. The air brakes build up at a rate `mb` that the decision sets.
The track maps are unknown: the claims assume only bounds on them (`Bounds`, `TrackBounds`).
-/

/-- The state that evolves: position `p`, velocity `v`, and unsaturated air-brake acceleration
`ab`. -/
structure TrainState where
  p : ℝ
  v : ℝ
  ab : ℝ
  deriving ODEState

/-- What the controller decides in a cycle. -/
inductive Decision where
  /-- Free driving with locomotive acceleration `al`. The air brakes are released. -/
  | drive (al : ℝ)
  /-- Full service braking. The air brakes start building up. -/
  | brake
  /-- A stopped train stays stopped. -/
  | hold

/-- Model 2's train ODE under locomotive acceleration `al` and air-brake buildup rate `mb` -/
def trainODE (params : Parameters) (track : Track) (al mb : ℝ) : TrainState → TrainState
  | { p, v, ab } =>
    { p := v
      v := acceleration params track (al + max ab params.abmax) p v
      ab := mb }

/-- The train on its track. Driving with `al` leaves the air brakes as they are; braking applies
full service braking and builds up the air brakes at rate `mp`; holding keeps everything as it
is. The train never moves backwards. -/
def trainPlant (params : Parameters) (track : Track) : Plant Unit TrainState Decision where
  dynamics _
    | .drive al => trainODE params track al 0
    | .brake => trainODE params track (-params.bmax) params.mp
    | .hold => fun _ => { p := 0, v := 0, ab := 0 }
  domain _ s := 0 ≤ s.v

/-! ## The controller -/

/-- Model 1's control cycle: drive freely, if the stopping distance `stopDist p v` fits before the
end of movement authority `e`, with any acceleration in `[-bmax, amax)`, or brake, or hold a
stopped train. Braking is always possible. -/
def trainController (params : Parameters) (stopDist : ℝ → ℝ → ℝ) (e p v : ℝ) : SetM Decision := do
  let free ← choose Bool
  if free then
    unless stopDist p v < e - p do abort
    let al ← choose ℝ
    unless -params.bmax ≤ al ∧ al < params.amax do abort
    return .drive al
  else
    let stay ← choose Bool
    if stay then
      unless v = 0 do abort
      return .hold
    else
      return .brake

/-- Free driving releases the air brakes. -/
def release : Decision → TrainState → TrainState
  | .drive _, { p, v, .. } => { p, v, ab := 0 }
  | .brake, s => s
  | .hold, s => s

/-! ## The hybrid program -/

/-- Model 1 with Model 2's dynamics: a decision at least every `T`, with the stopping distance
`stopDist`. The parameter fact `0 < T` is an argument, so the model exists only for a positive
period. -/
def trainModel (params : Parameters) (track : Track) (hT : 0 < params.T)
    (stopDist : ℝ → ℝ → ℝ) (e : ℝ) : SimpleTimeTriggeredModel (trainPlant params track) where
  period := ⟨params.T, hT⟩
  controller _ _ s _ := trainController params stopDist e s.p s.v
  reset _ := release

#show_hp trainModel

/-!
## The five controllers

All five controllers are `trainModel` and differ only in their stopping distance: an upper bound
on how far the train gets if it drives for one more period and then brakes until it stops. Free
driving is allowed only while that distance fits before `e`. Each estimate refines the one
before, and so lets the train drive closer to `e`.

### The Conservative Controller

The exact stopping distance of Model 2 has no polynomial closed form: even without air
brakes, the Davis resistance leads to trigonometric solutions. The controller instead
uses a polynomial upper bound, obtained from an upper bound on the acceleration.

The controller bounds each term of the acceleration by its worst case. The track maps
are unknown, so slope is taken to be the steepest downhill slope `ms` everywhere.
Curves, Davis resistance and air brakes can only slow the train, so they are taken to
be zero. Then the train speeds up by at most `amax + ms` while driving, and slows down
by at least `bmax - ms` while braking. (see Section IV-B)

The estimate is `stopDistConservative` (Eq. (4)): one more period of driving at `amax + ms`, then
braking at `bmax - ms` (`brakeDistConservative`).
-/

/-- The conservative controller: the stopping distance of Eq. (4), with Model 2's dynamics.
Theorem IV.1 is its claim, `conservative_verified` in `Challenge.lean`. -/
def conservative (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ) :=
  trainModel
    (params := params)
    (track := track)
    (hT := hT)
    (stopDist := fun _ v => stopDistConservative params v)
    (e := e)

/-!
### The Slope-and-Curve Controller: Exploiting Track Slope and Curve

At runtime, the controller knows the slope and curve at its current position. Track
changes are gradual: slope changes by at most `hmax` and curve acceleration by at most
`ccft` per unit length. If `u` bounds the velocity during the next control period, the
train travels at most `u * T`, so slope rises by at most `u * hmax * T`, and curve by
at most `u * ccft * T`. Both also stay below their global bounds `ms` and `0`.
(see Sections V-A and V-B and V-C)

The estimate is `stopDistSlope` (Eq. (8)): it drives with the bounds `upperSlope` and
`upperCurve`, where `u` is `baseUpperVelocity`, and still brakes as the conservative controller
does.
-/

/-- The slope-and-curve controller: the stopping distance of Eq. (8), with Model 2's dynamics.
Theorem V.1 is its claim, `slope_verified` in `Challenge.lean`. -/
def slope (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ) :=
  trainModel
    (params := params)
    (track := track)
    (hT := hT)
    (stopDist := stopDistSlope params track)
    (e := e)

/-!
### The Air-Brake Controller: Exploiting Air Brakes

So far, braking distances counted only the service braking `bmax`, which acts at once,
and ignored the air brakes, which build up on top of it. Once braking starts, the
air-brake acceleration `ab` becomes more negative at rate `mp`, so the air brakes get
stronger, until it saturates at `abmax`. With the slope bounded pessimistically by
`ms`, and curve and resistance by zero, the deceleration during this buildup is
`bmax - ms - ab`: service braking, minus the worst-case slope, plus the air brakes.
It grows as `ab` decreases.

Braking therefore has two phases. The buildup phase ends when the air brakes saturate
or when the train stops, whichever happens first. If the train is still moving, it then
brakes with constant deceleration `bmax - ms - abmax`. The air-brake-aware braking
distance integrates both phases. (see Section V-D)

The estimate is `stopDistAir` (Eq. (12)): it drives as `stopDistSlope` does and brakes with
`brakeDistAir`, starting from released air brakes.
-/

/-- The air-brake controller: the stopping distance of Eq. (12), with Model 2's dynamics.
Theorem V.2 is its claim, `airBrake_verified` in `Challenge.lean`. -/
def airBrake (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ) :=
  trainModel
    (params := params)
    (track := track)
    (hT := hT)
    (stopDist := stopDistAir params track)
    (e := e)

/-!
### The Taylor Controller: Exploiting Resistance

The earlier controllers ignore the Davis resistance, although it slows a fast train
considerably. Using it exactly is not possible in a formula: with resistance, the speed
over time has no polynomial solution. The Taylor controller approximates instead. It
assumes that the resistance keeps its current value for the whole control period, and
adds that value to the acceleration bound. This gives a lower estimate of the speed at
the end of the period, and so a shorter braking distance.

The estimate is safe only while the train speeds up. Its speed then rises, the real
resistance becomes stronger than the assumed one, and the train ends up slower than
estimated. While the train slows down, the opposite holds: the real resistance becomes
weaker, and the train ends up faster than estimated. The Taylor estimate is therefore
used only if the train accelerates at full throttle. Otherwise the controller falls
back to the air-brake-aware estimate, which ignores resistance. (see Section V-E)

In the paper's proof, the real train is compared with a "ghost" train that always
experiences the worst-case slope and curve.

The estimate is `stopDistGuardedTaylor` (Eqs. (13)–(15)): `stopDistTaylor`, which brakes from
the velocity bound `taylorVelocity`, where the guard allows it, and `stopDistAir` otherwise.
-/

/-- The Taylor controller: the guarded stopping distance of Eqs. (13)–(15), with Model 2's
dynamics. Theorem V.3 is its claim, `taylor_verified` in `Challenge.lean`. -/
def taylor (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ) :=
  trainModel
    (params := params)
    (track := track)
    (hT := hT)
    (stopDist := stopDistGuardedTaylor params track)
    (e := e)

/-!
### The Freight Controller: The FRA Freight Train

The last controller runs on the physical FRA model. The forces acting on the train are
`-F_G - F_C - F_B + F_L - F_R = m_T * a`, with grade force `F_G = A_G * w * grade(p)`,
curve force `F_C = A_C * w * curve(p)`, and Davis resistance
`F_R = A_R * w + B_R * n + C_R * w * v + D_R * v ^ 2`. (see Section III-B, Eq. (1))

The paper obtains Model 5 from Model 4 by uniform substitution, replacing the abstract
accelerations by these forces divided by the train mass. In `Defs`, the same substitution is
an ordinary Lean definition (`Freight.parameters`, `Freight.track`). The archived freight model
uses feet and seconds, converts the Davis speed coefficients from miles per hour, and computes
weight in tons.
(see Section VI, Model 5)
-/

/-- The freight controller: the Taylor controller with the FRA forces and track maps. The FRA
forces leave the period `T` as it is. Corollary VI.1 is its claim, `freight_verified` in
`Challenge.lean`. -/
def freight (freight : Freight) (params : Parameters) (hT : 0 < params.T) (e : ℝ) :=
  taylor
    (params := freight.parameters params)
    (track := freight.track)
    (hT := hT)
    (e := e)

end

end EMSOFT22.Structured
