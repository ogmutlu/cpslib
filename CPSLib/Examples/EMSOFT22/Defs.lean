import CPSLib.Core.ODE

/-!
# Verified Train Controllers (EMSOFT22): shared definitions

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

This file holds what both formulations of the case study use: the abstract dynamics, the
stopping-distance estimates of the controllers, the FRA instantiation, and the assumptions on
the constants and the track. The controllers and the train's motion are modelled twice:
- `Direct/`: the paper's Models 1 to 5, transcribed directly as programs.
- `Structured/`: the same controllers as simple time-triggered models of `CPSLib.Stdlib.Models`.
-/

open CPSLib

namespace EMSOFT22

noncomputable section

/-!
## The Abstract Train Dynamics
-/

/--
Symbolic parameters of the abstract train dynamics. They are left symbolic so that safety
holds for every railroad that instantiates them.
- `amax`, `bmax`: locomotive acceleration and service braking bounds.
- `a1`, `a2`: linear and quadratic Davis resistance coefficients.
- `ms`: bound on the magnitude of slope acceleration (steepest permitted slope).
- `T`: maximum control period.
- `abmax`: saturated air-brake acceleration.
- `mp`: air-brake buildup rate.
- `hmax`, `mc`, `ccft`: used only by the refined controllers. They bound the change of
  slope per unit length, the curve acceleration from below, and the change of curve
  acceleration per unit length.
-/
structure Parameters where
  amax : ℝ
  bmax : ℝ
  a1 : ℝ
  a2 : ℝ
  ms : ℝ
  T : ℝ
  abmax : ℝ
  mp : ℝ
  hmax : ℝ
  mc : ℝ
  ccft : ℝ

/--
The track, given by two maps from a position on the track to an acceleration of the train.
These maps are unknown when proving safety; only bounds on them are assumed.
- `slope p`: acceleration due to the track's grade at position `p` (`aₛ(p)` in the paper).
  Positive on a downhill slope, negative uphill.
- `curve p`: acceleration due to the track's curvature at position `p` (`a꜀(p)` in the
  paper). Curves only slow the train, so it is assumed to be at most zero.
-/
structure Track where
  slope : (p : ℝ) → ℝ
  curve : (p : ℝ) → ℝ

/--
Velocity-dependent resistance from the Davis equation, `a1 * v + a2 * v ^ 2`.
With `a1, a2 < 0` it decelerates a forward-moving train. (see Section III-B/C)
-/
def resistance (params : Parameters) (v : ℝ) : ℝ := params.a1 * v + params.a2 * v ^ 2

/--
The train's total acceleration at position `p` and velocity `v`, where `al` combines
locomotive and air-brake acceleration. (see Eq. (2))
-/
def acceleration (params : Parameters) (track : Track) (al p v : ℝ) : ℝ :=
  al + track.slope p + resistance params v + track.curve p

/-!
## Theorem IV.1: The Conservative Stopping Distance

The exact stopping distance of Model 2 has no polynomial closed form: even without air
brakes, the Davis resistance leads to trigonometric solutions. The controller instead
uses a polynomial upper bound, obtained from an upper bound on the acceleration.

The controller bounds each term of the acceleration by its worst case. The track maps
are unknown, so slope is taken to be the steepest downhill slope `ms` everywhere.
Curves, Davis resistance and air brakes can only slow the train, so they are taken to
be zero. Then the train speeds up by at most `amax + ms` while driving, and slows down
by at least `bmax - ms` while braking. (see Section IV-B)
-/

/--
Upper bound on velocity after one control period of driving with acceleration at most
`amax + ms`. (see Eq. (3), at `t = T`)
-/
def baseUpperVelocity (params : Parameters) (v : ℝ) : ℝ :=
  v + (params.amax + params.ms) * params.T

/--
Conservative braking distance: the distance to stop from velocity `v` when braking
starts immediately, with deceleration at least `bmax - ms`. It ignores the helpful air
brakes and resistance. (see Eq. (5))
-/
def brakeDistConservative (params : Parameters) (v : ℝ) : ℝ :=
  v ^ 2 / (2 * (params.bmax - params.ms))

/--
Conservative stopping distance: the distance covered while driving for one more control
period, plus the braking distance from the velocity reached. (see Eq. (4))
-/
def stopDistConservative (params : Parameters) (v : ℝ) : ℝ :=
  v * params.T + (params.amax + params.ms) / 2 * params.T ^ 2 +
    brakeDistConservative params (baseUpperVelocity params v)

/-!
## Theorem V.1: Exploiting Track Slope and Curve

At runtime, the controller knows the slope and curve at its current position. Track
changes are gradual: slope changes by at most `hmax` and curve acceleration by at most
`ccft` per unit length. If `u` bounds the velocity during the next control period, the
train travels at most `u * T`, so slope rises by at most `u * hmax * T`, and curve by
at most `u * ccft * T`. Both also stay below their global bounds `ms` and `0`.
(see Sections V-A and V-B and V-C)
-/

/--
Upper bound on the slope acceleration during the next control period, `āₛ(p)`: the
tighter of
- the slope here plus its largest possible rise within one period, and
- the global bound `ms`. (see Section V-C)
-/
def upperSlope (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  min (track.slope p + baseUpperVelocity params v * params.hmax * params.T) params.ms

/--
Upper bound on the curve acceleration during the next control period, `ā꜀(p)`: the
tighter of
- the curve acceleration here plus its largest possible rise within one period, and
- the global bound `0`. (see Section V-C)
-/
def upperCurve (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  min (track.curve p + baseUpperVelocity params v * params.ccft * params.T) 0

/-- Upper bound on the acceleration while driving, using the refined track bounds. -/
def upperAcceleration (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  params.amax + upperSlope params track p v + upperCurve params track p v

/-- Track-aware velocity bound at the end of a control period. (see Eq. (7)) -/
def upperVelocity (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  v + upperAcceleration params track p v * params.T

/-- Track-aware bound on the distance covered while driving for one control period. -/
def upperDistance (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  v * params.T + upperAcceleration params track p v / 2 * params.T ^ 2

/--
Slope-and-curve stopping distance: how far the train gets if it drives for one more
control period and then brakes to a stop. It is the sum of
- `upperDistance`: the distance covered while driving, using the current slope and curve;
- `brakeDistConservative` from `upperVelocity`: the distance to brake from the speed
  reached. Braking still assumes the steepest slope `ms`.
(see Eq. (8))
-/
def stopDistSlope (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  upperDistance params track p v + brakeDistConservative params (upperVelocity params track p v)

/-!
## Theorem V.2: Exploiting Air Brakes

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
-/

/-- Time until the air brakes saturate, starting from `ab`. (`ta` in Model 3) -/
def saturationTime (params : Parameters) (ab : ℝ) : ℝ :=
  (params.abmax - ab) / params.mp

/--
Time until the train stops, pretending the air brakes never saturate and keep getting
stronger. With `b = bmax - ms - ab`, the speed during buildup is
`v - b * t + mp / 2 * t ^ 2` (Eq. (10)). This is the time `t` at which that speed
reaches zero, by the quadratic formula. (`tp` in Model 3)

Follows the artifacts: it uses a square root and `bmax - ms - ab`,
rather than the paper's Eq. (11).
-/
def buildupStoppingTime (params : Parameters) (v ab : ℝ) : ℝ :=
  let b := params.bmax - params.ms - ab
  (b - |Real.sqrt (b ^ 2 - 2 * params.mp * v)|) / params.mp

/--
Duration of the buildup phase, ending when the air brakes saturate or the train stops.
(`tb` in Eq. (11))
-/
def buildupTime (params : Parameters) (v ab : ℝ) : ℝ :=
  min (saturationTime params ab) (buildupStoppingTime params v ab)

/--
Air-brake-aware braking distance from velocity `v` and air-brake acceleration `ab`: the
distance `buildupDist` covered during buildup, plus the distance `saturatedDist` to stop
from the velocity `vf` at its end with saturated air brakes. If the train stops during
buildup, `vf` is zero. (see Eq. (12), with the artifact's signs)
-/
def brakeDistAir (params : Parameters) (v ab : ℝ) : ℝ :=
  let tb := buildupTime params v ab
  let b := params.bmax - params.ms - ab
  let vf := v - b * tb + params.mp / 2 * tb ^ 2
  let buildupDist := v * tb - b / 2 * tb ^ 2 + params.mp / 6 * tb ^ 3
  let saturatedDist := vf ^ 2 / (2 * (params.bmax - params.ms - params.abmax))
  buildupDist + saturatedDist

/--
Air-brake-aware stopping distance: the track-aware driving distance, plus the
air-brake-aware braking distance from the track-aware velocity bound. Free driving
releases the air brakes, so braking starts with `ab = 0`. (see Eq. (12))
-/
def stopDistAir (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  upperDistance params track p v + brakeDistAir params (upperVelocity params track p v) 0

/-!
## Theorem V.3: Exploiting Resistance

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
-/

/--
First-order Taylor bound on the velocity at the end of a control period, including the
Davis resistance at the current velocity. (see Section V-E)
-/
def taylorVelocity (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  v + (upperAcceleration params track p v + resistance params v) * params.T

/--
Taylor stopping distance: as `stopDistAir`, but braking starts from the Taylor velocity
bound. It is an upper bound only while the train accelerates; see
`stopDistGuardedTaylor`. (see Eq. (13))
-/
def stopDistTaylor (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  upperDistance params track p v + brakeDistAir params (taylorVelocity params track p v) 0

/--
The stopping distance of the Taylor controller. If the train accelerates at full
throttle, the Taylor estimate applies, and the controller uses the smaller of it and the
air-brake-aware estimate. Otherwise it falls back to the air-brake-aware estimate.

The paper and `V_III_taylor.kyx` state the free-driving test as a formula instead:
`stopDistAir < e - p    ∨   (0 < acceleration ∧ stopDistTaylor < e - p)`. Testing
`stopDistGuardedTaylor < e - p` is equivalent, since `min a b < x` holds exactly when
`a < x` or `b < x`. (see Eqs. (14)--(15))

Follows `V_III_taylor.kyx`, which differs from the paper: its fallback is `stopDistAir`
rather than `stopDistSlope`, and its guard requires strictly positive actual
acceleration at full throttle, rather than nonnegative acceleration with the upper
slope and curve bounds.
-/
def stopDistGuardedTaylor (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  if 0 < acceleration params track params.amax p v
  then min (stopDistAir params track p v) (stopDistTaylor params track p v)
  else stopDistAir params track p v

/-!
## Corollary VI.1: The FRA Freight Train

The last model is the physical FRA model. The forces acting on the train are
`-F_G - F_C - F_B + F_L - F_R = m_T * a`, with grade force `F_G = A_G * w * grade(p)`,
curve force `F_C = A_C * w * curve(p)`, and Davis resistance
`F_R = A_R * w + B_R * n + C_R * w * v + D_R * v ^ 2`. (see Section III-B, Eq. (1))

The paper obtains Model 5 from Model 4 by uniform substitution, replacing the abstract
accelerations by these forces divided by the train mass. Here, the same substitution is
an ordinary Lean definition. The archived freight model uses feet and seconds,
converts the Davis speed coefficients from miles per hour, and computes weight in tons.
(see Section VI, Model 5)
-/

/--
Physical constants and track maps, named as in the FRA model and the freight artifact.
- `AR`, `BR`, `CR`, `DR`: Davis resistance coefficients.
- `AG`, `AC`: grade and curve force coefficients.
- `locomotiveForce`, `brakeForce`: locomotive tractive effort and brake force.
- `axles`, `mass`, `gravity`: number of axles, train mass, and gravity.
- `grade`, `curve`: average track grade and curvature at each position.
-/
structure Freight where
  AR : ℝ
  BR : ℝ
  CR : ℝ
  DR : ℝ
  AG : ℝ
  AC : ℝ
  locomotiveForce : ℝ
  brakeForce : ℝ
  axles : ℝ
  mass : ℝ
  gravity : ℝ
  grade : ℝ → ℝ
  curve : ℝ → ℝ

/-- Train weight in tons, as in `VI_I_taylor_freight.kyx`. -/
def Freight.weight (freight : Freight) : ℝ := freight.mass * freight.gravity / 2000

/--
Substitute the physical forces for the abstract locomotive, braking, and Davis
coefficients. The constant Davis terms reduce the locomotive acceleration and add to
the braking. The other parameters (track bounds, period, and air brakes) remain
symbolic. (see Corollary VI.1)
-/
def Freight.parameters (freight : Freight) (params : Parameters) : Parameters :=
  let w := freight.weight
  { params with
    amax := (freight.locomotiveForce - (freight.AR * w + freight.BR * freight.axles)) /
      freight.mass
    bmax := (freight.brakeForce + (freight.AR * w + freight.BR * freight.axles)) / freight.mass
    a1 := -(3600 / 5280) * (freight.CR * w) / freight.mass
    a2 := -(3600 / 5280 : ℝ) ^ 2 * freight.DR / freight.mass }

/-- Substitute grade and curve forces, divided by mass, for the abstract track maps. -/
def Freight.track (freight : Freight) : Track :=
  { slope := fun p => -freight.AG * freight.weight * freight.grade p / freight.mass
    curve := fun p => -freight.AC * freight.weight * freight.curve p / freight.mass }

/-!
## Assumptions on the Constants and the Track
-/

/--
Assumptions on the constants and track maps shared by all controllers: the locomotive
can accelerate, the brakes overcome the steepest downhill slope `ms`, Davis resistance
decelerates, air brakes decelerate and build up, slope is bounded by `ms`, and curves
only decelerate. (see Eq. (6))

The track maps are arbitrary functions. dL interprets its function symbols as smooth maps,
so the artifact's theorems cover only smooth tracks.
-/
@[reducible]
def Bounds (params : Parameters) (track : Track) : Prop :=
  0 < params.amax ∧ 0 < params.bmax ∧ params.a1 < 0 ∧ params.a2 < 0 ∧
    0 ≤ params.ms ∧ 0 < params.T ∧ 0 < params.bmax - params.ms ∧
    params.abmax < 0 ∧ params.mp < 0 ∧
    (∀ p, |track.slope p| ≤ params.ms) ∧ (∀ p, track.curve p ≤ 0)

/--
Track changes are gradual: between any two positions, slope and curve differ by at most
`hmax` and `ccft` times their distance. (see Sections V-A and V-B and Eq. (9))

No derivative is involved, so the maps may have corners, as the curve acceleration averaged
over a train that passes from a straight track onto a curve does (Section V-B, footnote 2).
For differentiable maps this is the bound `|deriv slope x| ≤ hmax` of Section V-A, and Eq. (9)
is that bound times a speed `x' ≥ 0`, the form dL can write. The paper and the artifact
quantify over negative `x'` as well, which forces `hmax = ccft = 0` and constant track maps;
the artifact's proof only uses the premise with `x'` the train's speed.
-/
@[reducible]
def GradualTrack (params : Parameters) (track : Track) : Prop :=
  (∀ x y, |track.slope x - track.slope y| ≤ params.hmax * |x - y|) ∧
    (∀ x y, |track.curve x - track.curve y| ≤ params.ccft * |x - y|)

/--
The assumptions of the track-aware controllers: in addition to `Bounds`, the locomotive
overcomes the steepest uphill slope and curve, curve acceleration is bounded below by
`mc`, and track changes are gradual. (see Eq. (9))
-/
@[reducible]
def TrackBounds (params : Parameters) (track : Track) : Prop :=
  Bounds params track ∧ 0 < params.amax - params.ms ∧
    0 < params.amax - params.ms + params.mc ∧
    0 ≤ params.hmax ∧ params.mc ≤ 0 ∧ 0 ≤ params.ccft ∧
    (∀ p, params.mc ≤ track.curve p) ∧ GradualTrack params track

end

end EMSOFT22
