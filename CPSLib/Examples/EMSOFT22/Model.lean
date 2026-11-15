import CPSLib.Core.ODE
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Verified Train Controllers (EMSOFT22)

A freight train must stop strictly before the end of its movement authority.
The controller alternates free driving or braking with continuous motion for at
most `T` time units. Motion includes slope, curve resistance, Davis resistance,
and gradually building air brakes, even when the controller's distance estimate
ignores some of those effects.

The four controllers successively exploit more of this physics. Definitions follow
the paper's Models 1--4 and the published KeYmaera X artifacts saved under
`keymaera/EMSOFT22/`. Where printed equations disagree with the artifacts, the
artifacts take precedence; see that directory's README for the precise differences.
-/

open CPSLib

namespace EMSOFT22

open scoped ContDiff

noncomputable section

/-!
## Train, track, and parameters

All accelerations are signed: slope may accelerate or decelerate, while curve
resistance, Davis resistance, and engaged air brakes decelerate a forward train.
The magnitude `bmax` of service braking is positive; `abmax` and `mp` are negative.
-/

/--
Symbolic parameters of the abstract train model.
`amax` and `bmax` bound locomotive acceleration and service braking;
`a1` and `a2` are the Davis resistance coefficients; `ms` bounds slope acceleration;
`T` is the maximum control period; `abmax` is saturated air-brake acceleration;
`mp` is its buildup rate. The refined controllers also use the spatial slope-change
bound `hmax`, curve acceleration lower bound `mc`, and curve-change bound `ccft`.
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

/-- Position-dependent accelerations from track grade and curvature. -/
structure Track where
  slope : ℝ → ℝ
  curve : ℝ → ℝ

/-- Smooth interpretations of the artifact's two uninterpreted track functions. -/
@[reducible]
def Track.Smooth (track : Track) : Prop :=
  ContDiff ℝ ∞ track.slope ∧ ContDiff ℝ ∞ track.curve

/--
Train position `p`, forward velocity `v`, unsaturated air-brake acceleration `ab`,
chosen locomotive acceleration `al`, air-brake buildup rate `mb`, and cycle clock `t`.
The physical air-brake acceleration is `max ab abmax`. The unsaturated `ab` keeps
decreasing even after saturation. Each control cycle resets `t`, but not each mode.
`ab0` retains the artifact's `airBrake0` bookkeeping variable, assigned before
the air-brake controller's inner mode loop and otherwise unchanged.
-/
structure Train where
  p : ℝ
  v : ℝ
  ab : ℝ
  al : ℝ
  mb : ℝ
  t : ℝ
  ab0 : ℝ := 0

/-- Velocity-dependent resistance from the Davis equation, Section III-C. -/
def resistance (params : Parameters) (v : ℝ) : ℝ := params.a1 * v + params.a2 * v ^ 2

/-- Total acceleration with a specified locomotive-plus-air-brake acceleration. -/
def acceleration (params : Parameters) (track : Track) (al p v : ℝ) : ℝ :=
  al + track.slope p + resistance params v + track.curve p

/-!
## Conservative and track-aware stopping estimates

A braking distance assumes braking starts immediately. A stopping distance allows
one more control period of free driving before braking. These are controller
estimates; the actual train always follows the full dynamics.
-/

/-- Conservative braking distance, Eq. (5), ignoring helpful air brakes and resistance. -/
def brakeDistConservative (params : Parameters) (v : ℝ) : ℝ :=
  v ^ 2 / (2 * (params.bmax - params.ms))

/-- Velocity bound independent of the current track, Eq. (3). -/
def baseUpperVelocity (params : Parameters) (v : ℝ) : ℝ :=
  v + (params.amax + params.ms) * params.T

/-- Conservative stopping distance, Eq. (4). -/
def stopDistConservative (params : Parameters) (v : ℝ) : ℝ :=
  v * params.T + (params.amax + params.ms) / 2 * params.T ^ 2 +
    brakeDistConservative params (baseUpperVelocity params v)

/-- Slope acceleration upper bound over the next control period, Section V-C. -/
def upperSlope (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  min (track.slope p + baseUpperVelocity params v * params.hmax * params.T) params.ms

/-- Curve acceleration upper bound over the next control period, Section V-C. -/
def upperCurve (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  min (track.curve p + baseUpperVelocity params v * params.ccft * params.T) 0

/-- Acceleration bound using the train's current track information. -/
def upperAcceleration (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  params.amax + upperSlope params track p v + upperCurve params track p v

/-- Track-aware velocity estimate at the end of a control period, Eq. (7). -/
def upperVelocity (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  v + upperAcceleration params track p v * params.T

/-- Track-aware distance estimate during one control period. -/
def upperDistance (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  v * params.T + upperAcceleration params track p v / 2 * params.T ^ 2

/--
Slope-and-curve stopping distance, Eq. (8), using the artifact's addition of the
braking distance. The printed equation has a minus sign at that position.
-/
def stopDistSlope (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  upperDistance params track p v + brakeDistConservative params (upperVelocity params track p v)

/-!
## Air-brake and Taylor estimates

During buildup, the pessimistic braking acceleration is `-(bmax - ms - ab)`.
The buildup phase ends when the air brakes saturate or the train stops, whichever
happens first. The estimate integrates that phase and then the saturated phase.
-/

/-- Time to saturation from the current unsaturated air-brake acceleration. -/
def saturationTime (params : Parameters) (ab : ℝ) : ℝ :=
  (params.abmax - ab) / params.mp

/--
Stopping time if air brakes could build indefinitely. Follows `prStoppingTime`
in the artifacts: a square root and `bmax - ms - ab`, rather than printed Eq. (11).
-/
def rampStoppingTime (params : Parameters) (v ab : ℝ) : ℝ :=
  let b := params.bmax - params.ms - ab
  (b - |Real.sqrt (b ^ 2 - 2 * params.mp * v)|) / params.mp

/-- Duration of buildup before saturation or stopping (`buildupT` in the artifacts). -/
def buildupTime (params : Parameters) (v ab : ℝ) : ℝ :=
  min (saturationTime params ab) (rampStoppingTime params v ab)

/--
Air-brake-aware braking distance, Eq. (12) with the artifact's signs.
The argument `ab` is the effective (saturated) acceleration when used as an invariant.
-/
def brakeDistAir (params : Parameters) (v ab : ℝ) : ℝ :=
  let tb := buildupTime params v ab
  let b := params.bmax - params.ms - ab
  let vf := v - b * tb + params.mp / 2 * tb ^ 2
  v * tb - b / 2 * tb ^ 2 + params.mp / 6 * tb ^ 3 +
    vf ^ 2 / (2 * (params.bmax - params.ms - params.abmax))

/-- Air-brake-aware stopping distance, Eq. (12). Free driving releases the air brakes. -/
def stopDistAir (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  upperDistance params track p v + brakeDistAir params (upperVelocity params track p v) 0

/-- First-order Taylor velocity estimate including Davis resistance, Section V-E. -/
def taylorVelocity (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  v + (upperAcceleration params track p v + resistance params v) * params.T

/-- Taylor stopping distance, Eq. (13), applicable only with its acceleration guard. -/
def stopDistTaylor (params : Parameters) (track : Track) (p v : ℝ) : ℝ :=
  upperDistance params track p v + brakeDistAir params (taylorVelocity params track p v) 0

/--
Free-driving test in `V_III_taylor.kyx`. Its fallback is `stopDistAir`, and its
Taylor branch requires strictly positive actual acceleration at full throttle.
The paper's Eqs. (14)--(15) use a different guard and fallback; see the source guide.
-/
def TaylorSafe (params : Parameters) (track : Track) (e : ℝ) (train : Train) : Prop :=
  stopDistAir params track train.p train.v < e - train.p ∨
    (0 < acceleration params track params.amax train.p train.v ∧
      stopDistTaylor params track train.p train.v < e - train.p)

/-!
## Continuous dynamics

Model 2 follows `p' = v`, `v' = al + max(ab, abmax) + slope(p) + resistance(v)
+ curve(p)`, `ab' = mb`, and `t' = 1`, subject to `t <= T` and `v >= 0`.
Tuple coordinates give the vector field a native real normed-space representation.
-/

/-- Coordinates `(p, v, ab, t)` that evolve; the controls `al` and `mb` stay fixed. -/
abbrev MotionState := ℝ × ℝ × ℝ × ℝ

/-- Full train vector field from Model 2. -/
def motionODE (params : Parameters) (track : Track) (al mb : ℝ) :
    MotionState → MotionState
  | (p, v, ab, _t) =>
    (v, acceleration params track (al + max ab params.abmax) p v, mb, 1)

/-- Evolution domain shared by all motion modes. -/
def motionDomain (params : Parameters) : MotionState → Prop
  | (_p, v, _ab, t) => t ≤ params.T ∧ 0 ≤ v

/-- Follow the full dynamics for an arbitrary permitted duration. -/
def dynamics (params : Parameters) (track : Track) (train : Train) : SetM Train := do
  let (p, v, ab, t) ← evolve (motionODE params track train.al train.mb)
    (motionDomain params) (train.p, train.v, train.ab, train.t)
  return { train with p, v, ab, t }

/-- The three evolution branches of Model 3. -/
inductive AirBrakeMode where
  | saturated
  | saturationFirst
  | stopFirst
deriving DecidableEq, Repr

/-- Mode-specific air-brake acceleration; raw buildup continues after saturation. -/
def AirBrakeMode.airAcceleration (mode : AirBrakeMode) (params : Parameters) (ab : ℝ) : ℝ :=
  match mode with
  | .saturated => params.abmax
  | .saturationFirst | .stopFirst => ab

/-- Model 3's vector fields use the appropriate branch of `max ab abmax`. -/
def modeODE (params : Parameters) (track : Track) (al mb : ℝ) (mode : AirBrakeMode) :
    MotionState → MotionState
  | (p, v, ab, _t) =>
    (v, acceleration params track (al + mode.airAcceleration params ab) p v, mb, 1)

/-- Model 3's mode constraints, in addition to the common clock and speed bounds. -/
def modeDomain (params : Parameters) (mode : AirBrakeMode) (st : MotionState) : Prop :=
  motionDomain params st ∧
    match mode with
    | .saturated => st.2.2.1 ≤ params.abmax
    | .saturationFirst => params.abmax ≤ st.2.2.1 ∧
        saturationTime params st.2.2.1 ≤ rampStoppingTime params st.2.1 st.2.2.1
    | .stopFirst => params.abmax ≤ st.2.2.1 ∧
        rampStoppingTime params st.2.1 st.2.2.1 ≤ saturationTime params st.2.2.1

/--
Any finite sequence of motion modes, including zero, as in Model 3's inner loop.
The clock is carried between modes, so the entire sequence lasts at most `T`
when it contains a continuous segment. It is reset by the outer controller only.
-/
def splitDynamics (params : Parameters) (track : Track) (train : Train) : SetM Train := do
  let mut train := train
  let n ← choose ℕ
  for _ in [:n] do
    let mode ← choose AirBrakeMode
    let (p, v, ab, t) ← evolve (modeODE params track train.al train.mb mode)
      (modeDomain params mode) (train.p, train.v, train.ab, train.t)
    train := { train with p, v, ab, t }
  return train

/-!
## Control programs

Each iteration resets the timer and either chooses free driving after its stopping
test, or commands service and air braking. Free driving permits any locomotive
acceleration in `[-bmax, amax)` and resets air-brake buildup to zero. Braking is
always an available choice; a failed stopping test rejects only the free-driving
branch. A natural-number choice represents arbitrary finite loop repetition.
-/

/-- Discrete control from Model 1, parameterized by the free-driving test. -/
def control (params : Parameters) (freeDriving : Train → Prop) (train : Train) : SetM Train := do
  let train := { train with t := 0 }
  let free ← choose Bool
  if free then
    ensure (freeDriving train)
    let al ← choose ℝ
    ensure (-params.bmax ≤ al ∧ al < params.amax)
    return { train with al, ab := 0, mb := 0 }
  else
    return { train with al := -params.bmax, mb := params.mp }

/-- Repeat discrete control and the selected dynamics any finite number of times. -/
def trainProg (params : Parameters) (freeDriving : Train → Prop)
    (dyn : Train → SetM Train) (train : Train) : SetM Train := do
  let mut train := train
  let n ← choose ℕ
  for _ in [:n] do
    train ← control params freeDriving train
    train ← dyn train
  return train

/-- Conservative controller, Theorem IV.1: Model 1 with Eq. (4), followed by Model 2. -/
def conservativeProg (params : Parameters) (track : Track) (e : ℝ) (train : Train) :
    SetM Train :=
  trainProg params (fun s => stopDistConservative params s.v < e - s.p)
    (dynamics params track) train

/-- Slope-and-curve controller, Theorem V.1: Eq. (8) with full Model 2 dynamics. -/
def slopeProg (params : Parameters) (track : Track) (e : ℝ) (train : Train) : SetM Train :=
  trainProg params (fun s => stopDistSlope params track s.p s.v < e - s.p)
    (dynamics params track) train

/--
Air-brake controller, Theorem V.2: Eq. (12) with mode-split Model 3 dynamics.
As in `V_II_airbrakes.kyx`, save the initial air-brake value before each inner loop.
-/
def airBrakeProg (params : Parameters) (track : Track) (e : ℝ) (train : Train) : SetM Train :=
  trainProg params (fun s => stopDistAir params track s.p s.v < e - s.p)
    (fun s => splitDynamics params track { s with ab0 := s.ab }) train

/-- Taylor controller, Theorem V.3: Model 4, following the artifact's stopping test. -/
def taylorProg (params : Parameters) (track : Track) (e : ℝ) (train : Train) : SetM Train :=
  trainProg params (TaylorSafe params track e) (splitDynamics params track) train

/-!
## FRA freight-train instantiation

The paper obtains Model 5 by uniform substitution. Here the same substitution is
an ordinary Lean definition. The archived freight model uses feet and seconds,
converts Davis speed coefficients from miles per hour, and computes weight in tons.
-/

/-- Physical constants and track maps named as in the FRA model and freight artifact. -/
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

/-- Smooth interpretations of the freight artifact's grade and curve functions. -/
@[reducible]
def Freight.Smooth (freight : Freight) : Prop :=
  ContDiff ℝ ∞ freight.grade ∧ ContDiff ℝ ∞ freight.curve

/-- Train weight in tons, as in `VI_I_taylor_freight.kyx`. -/
def Freight.weight (freight : Freight) : ℝ := freight.mass * freight.gravity / 2000

/--
Substitute physical force coefficients for the abstract locomotive and Davis
coefficients. The other parameters (track bounds, period, and air brakes) remain symbolic.
-/
def Freight.parameters (freight : Freight) (params : Parameters) : Parameters :=
  let w := freight.weight
  { params with
    amax := (freight.locomotiveForce - (freight.AR * w + freight.BR * freight.axles)) /
      freight.mass
    bmax := (freight.brakeForce + (freight.AR * w + freight.BR * freight.axles)) / freight.mass
    a1 := -(3600 / 5280) * (freight.CR * w) / freight.mass
    a2 := -(3600 / 5280 : ℝ) ^ 2 * freight.DR / freight.mass }

/-- Substitute grade and curvature forces divided by mass for the abstract track maps. -/
def Freight.track (freight : Freight) : Track :=
  { slope := fun p => -freight.AG * freight.weight * freight.grade p / freight.mass
    curve := fun p => -freight.AC * freight.weight * freight.curve p / freight.mass }

/-- FRA Taylor controller, Model 5 / Corollary VI.1, with the freight artifact's units. -/
def freightProg (freight : Freight) (params : Parameters) (e : ℝ) (train : Train) : SetM Train :=
  taylorProg (freight.parameters params) freight.track e train

end

end EMSOFT22
