import CPSLib.Examples.EMSOFT22.Defs

/-!
# Verified Train Controllers (EMSOFT22): the paper's models as programs

The paper's Models 1 to 5, transcribed directly: each controller is one hybrid program that
repeats a control cycle followed by the train's dynamics. The abstract dynamics, the stopping
distances and the FRA instantiation are those of `CPSLib.Examples.EMSOFT22.Defs`; the problem and
the idea behind each stopping distance are explained in `Structured/Model.lean`.
-/

open CPSLib

namespace EMSOFT22.Direct

noncomputable section

/--
The train state.
- `p`, `v`: position and forward velocity.
- `ab`: unsaturated air-brake acceleration. The physical air-brake acceleration is
  `max ab abmax`; `ab` keeps decreasing even after saturation.
- `al`: locomotive acceleration chosen by the controller.
- `mb`: air-brake buildup rate chosen by the controller.
- `t`: cycle clock, reset by each control cycle (not by each mode of Model 3).
- `ab0`: the KYX artifact's `airBrake0` bookkeeping variable. It is assigned before the
  air-brake controller's inner mode loop and otherwise unchanged.
-/
structure Train where
  p : ℝ
  v : ℝ
  ab : ℝ
  al : ℝ
  mb : ℝ
  t : ℝ
  ab0 : ℝ := 0

/-!
## Model 1: The Control Loop

The controller runs at least once every `T` time units. Each cycle it resets its timer
and checks whether free driving is still safe: if it accelerated for one more period
and then braked until it stopped, would the train stop before `e`? If so, it may drive
freely with any locomotive acceleration in `[-bmax, amax)`, releasing the air brakes.
Braking is always available: it applies service braking and builds up air brakes.

All controllers share this loop and differ only in their stopping-distance estimate
`stopDist`: free driving requires `stopDist < e - p`. The loop therefore takes `stopDist`
as a parameter, which the later controllers instantiate.
(see Section IV-A, Model 1, `α(stopDist)`)
-/

/--
One control cycle of Model 1, parameterized by the stopping-distance estimate `stopDist`.
Free driving requires the estimate to fit before the end of movement authority `e`.
A failed test rejects only the free-driving branch.
-/
def control (params : Parameters) (stopDist : Train → ℝ) (e : ℝ) (train : Train) :
    SetM Train := do
  -- Reset the cycle timer.
  let train := { train with t := 0 }
  let free ← choose Bool
  if free then
    -- Free driving: any acceleration in `[-bmax, amax)`, with released air brakes.
    unless stopDist train < e - train.p do abort
    let al ← choose ℝ
    unless -params.bmax ≤ al ∧ al < params.amax do abort
    return { train with al, ab := 0, mb := 0 }
  else
    -- Braking: full service braking, and air brakes start building up.
    return { train with al := -params.bmax, mb := params.mp }

/--
Repeat a control cycle followed by the dynamics `dyn` any finite number of times,
including zero. The dynamics will be Model 2 or its mode-split version Model 3.
Returns all possible final train states.
-/
def trainProg (params : Parameters) (stopDist : Train → ℝ) (e : ℝ)
    (dyn : Train → SetM Train) (train : Train) : SetM Train := do
  let mut train := train
  let n ← choose ℕ
  for _ in [:n] do
    train ← control params stopDist e train
    train ← dyn train
  return train

/-!
## Model 2: Train Dynamics

The train follows Eq. (2), together with the cycle clock: position changes with
velocity, velocity with total acceleration, the unsaturated air brakes with their
buildup rate, and the clock at rate one. Evolution stops at the latest when the clock
reaches `T`, and the train never moves backwards. (see Section IV-A, Model 2)
-/

/-- Coordinates `(p, v, ab, t)` that evolve; the controls `al` and `mb` stay fixed. -/
abbrev MotionState := ℝ × ℝ × ℝ × ℝ

/--
The full train ODE: `p' = v`, `ab' = mb`, `t' = 1`,
`v' = al + max(ab, abmax) + slope(p) + resistance(v) + curve(p)`. (see Model 2)
-/
def motionODE (params : Parameters) (track : Track) (al mb : ℝ) :
    MotionState → MotionState
  | (p, v, ab, _t) =>
    (v, acceleration params track (al + max ab params.abmax) p v, mb, 1)

/-- The evolution domain `t ≤ T ∧ v ≥ 0`, shared by all motion modes. (see Model 2) -/
def motionDomain (params : Parameters) : MotionState → Prop
  | (_p, v, _ab, t) => t ≤ params.T ∧ 0 ≤ v

/-- Follow the full train dynamics for any duration permitted by `motionDomain`. -/
def dynamics (params : Parameters) (track : Track) (train : Train) : SetM Train := do
  let (p, v, ab, t) ← evolve (motionODE params track train.al train.mb)
                             (motionDomain params)
                             (train.p, train.v, train.ab, train.t)
  return { train with p, v, ab, t }

/-!
## Theorem IV.1: The Conservative Controller

Model 1 with the conservative stopping distance `stopDistConservative`. (see Section IV-B)
The idea behind this stopping distance is explained in `Structured/Model.lean`.
-/

/--
Program for the conservative controller: Model 1 with the stopping distance of Eq. (4),
followed by the full Model 2 dynamics. (see Theorem IV.1 and `IV_I_conservative.kyx`)

See `EMSOFT22.Direct.conservative_safe` in `CPSLib.Examples.EMSOFT22.Direct.Challenge` for its
safety claim.
-/
def conservativeProg (params : Parameters) (track : Track) (e : ℝ) (train : Train) :
    SetM Train :=
  trainProg
    (params := params)
    (stopDist := fun train => stopDistConservative params train.v)
    (e := e)
    (dyn := dynamics params track)
    (train := train)

/-!
## Theorem V.1: Exploiting Track Slope and Curve

Model 1 with the slope-and-curve stopping distance `stopDistSlope`. (see Sections V-A to V-C)
The idea behind this stopping distance is explained in `Structured/Model.lean`.
-/

/--
Program for the slope-and-curve controller: Model 1 with the stopping distance of
Eq. (8), followed by the full Model 2 dynamics. (see Theorem V.1 and `V_I_slopecurve.kyx`)

See `EMSOFT22.Direct.slope_safe` in `CPSLib.Examples.EMSOFT22.Direct.Challenge` for its safety
claim.
-/
def slopeProg (params : Parameters) (track : Track) (e : ℝ) (train : Train) : SetM Train :=
  trainProg
    (params := params)
    (stopDist := fun train => stopDistSlope params track train.p train.v)
    (e := e)
    (dyn := dynamics params track)
    (train := train)

/-!
## Model 3 and Theorem V.2: Exploiting Air Brakes

Model 1 with the air-brake-aware stopping distance `stopDistAir`, followed by Model 3, a
mode split of Model 2's dynamics. (see Section V-D)
The idea behind this stopping distance is explained in `Structured/Model.lean`.

### Mode-split dynamics

Reasoning about `brakeDistAir` along the dynamics requires knowing which branches of
`max ab abmax` and of `buildupTime` apply. Model 3 therefore splits Model 2 into three
modes. Each mode follows the same ODE as Model 2, inside an evolution domain that fixes
those branches:
1. the air brakes are saturated,
2. the air brakes are building up, and will saturate before the train stops, or
3. the air brakes are building up, and the train will stop before they saturate.

A loop chooses among the modes, so the dynamics may switch between them freely. This
does not change the train's behavior: physically, at most one switch happens, from
mode 2 to mode 1 or from mode 2 to mode 3. (see Section V-D, Model 3)
-/

/-- The three evolution modes of Model 3. -/
inductive AirBrakeMode where
  | saturated
  | saturationFirst
  | stopFirst
deriving DecidableEq, Repr

/--
The evolution domain of each mode: Model 2's clock and speed bounds, together with the
mode's condition on the air brakes and on which of saturation and stopping comes first.
(see Model 3)
-/
def modeDomain (params : Parameters) (mode : AirBrakeMode) : MotionState → Prop
  | (p, v, ab, t) =>
    motionDomain params (p, v, ab, t) ∧
      match mode with
      | .saturated => ab ≤ params.abmax
      | .saturationFirst => params.abmax ≤ ab ∧
          saturationTime params ab ≤ buildupStoppingTime params v ab
      | .stopFirst => params.abmax ≤ ab ∧
          buildupStoppingTime params v ab ≤ saturationTime params ab

/--
Model 3: follow any finite sequence of motion modes, including none. Every mode follows
the ODE of Model 2 and differs only in its evolution domain.
The clock is carried between modes, so the whole sequence lasts at most `T`;
only the outer controller resets it.
-/
def splitDynamics (params : Parameters) (track : Track) (train : Train) : SetM Train := do
  let mut train := train
  let n ← choose ℕ
  for _ in [:n] do
    let mode ← choose AirBrakeMode
    let (p, v, ab, t) ← evolve (motionODE params track train.al train.mb)
                               (modeDomain params mode)
                               (train.p, train.v, train.ab, train.t)
    train := { train with p, v, ab, t }
  return train

/--
Program for the air-brake controller: Model 1 with the stopping distance of Eq. (12),
followed by the mode-split Model 3 dynamics. As in `V_II_airbrakes.kyx`, it records the
initial air-brake value in `ab0` before each inner loop. (see Theorem V.2)

See `EMSOFT22.Direct.air_brake_safe` in `CPSLib.Examples.EMSOFT22.Direct.Challenge` for its
safety claim.
-/
def airBrakeProg (params : Parameters) (track : Track) (e : ℝ) (train : Train) : SetM Train :=
  trainProg
    (params := params)
    (stopDist := fun train => stopDistAir params track train.p train.v)
    (e := e)
    (dyn := fun train => splitDynamics params track { train with ab0 := train.ab })
    (train := train)

/-!
## Model 4 and Theorem V.3: Exploiting Resistance

Model 1 with the guarded Taylor stopping distance `stopDistGuardedTaylor`, followed by the
mode-split Model 3 dynamics. (see Section V-E)
The idea behind this stopping distance is explained in `Structured/Model.lean`.
-/

/--
Program for the Taylor controller, Model 4: Model 1 with the guarded Taylor stopping
distance, followed by the mode-split Model 3 dynamics.
(see Theorem V.3 and `V_III_taylor.kyx`)

See `EMSOFT22.Direct.taylor_safe` in `CPSLib.Examples.EMSOFT22.Direct.Challenge` for its safety
claim.
-/
def taylorProg (params : Parameters) (track : Track) (e : ℝ) (train : Train) : SetM Train :=
  trainProg
    (params := params)
    (stopDist := fun train => stopDistGuardedTaylor params track train.p train.v)
    (e := e)
    (dyn := splitDynamics params track)
    (train := train)

/-!
## Theorems V.2 and V.3 with Model 2's Dynamics

The paper proves the air-brake and Taylor controllers safe for Model 3 and argues informally
that the mode split does not change the train's motion: braking changes mode at most once.
(see Section V-D) The mode split also applies to free driving, where the speed may cross the
boundary between the two buildup modes any number of times. The programs below run the same
controllers with Model 2's dynamics, the train ODE without modes, so their safety claims need
no such argument.
-/

/--
Program for the air-brake controller with Model 2's dynamics: Model 1 with the air-brake-aware
stopping distance, followed by the train ODE without the mode split.

See `EMSOFT22.Direct.air_brake_model2_safe` in `CPSLib.Examples.EMSOFT22.Direct.Challenge` for
its safety claim.
-/
def airBrakeModel2Prog (params : Parameters) (track : Track) (e : ℝ) (train : Train) :
    SetM Train :=
  trainProg
    (params := params)
    (stopDist := fun train => stopDistAir params track train.p train.v)
    (e := e)
    (dyn := dynamics params track)
    (train := train)

/--
Program for the Taylor controller with Model 2's dynamics: Model 1 with the guarded Taylor
stopping distance, followed by the train ODE without the mode split.

See `EMSOFT22.Direct.taylor_model2_safe` in `CPSLib.Examples.EMSOFT22.Direct.Challenge` for its
safety claim.
-/
def taylorModel2Prog (params : Parameters) (track : Track) (e : ℝ) (train : Train) :
    SetM Train :=
  trainProg
    (params := params)
    (stopDist := fun train => stopDistGuardedTaylor params track train.p train.v)
    (e := e)
    (dyn := dynamics params track)
    (train := train)

/-!
## Model 5 and Corollary VI.1: The FRA Freight Train

The Taylor controller with the FRA forces substituted for the abstract accelerations
(`Freight.parameters`, `Freight.track`). (see Section VI, Model 5)
The FRA forces are explained in `Structured/Model.lean`.
-/

/--
Program for the FRA freight train, Model 5: the Taylor controller with the physical
parameters and track. (see Corollary VI.1 and `VI_I_taylor_freight.kyx`)

See `EMSOFT22.Direct.freight_safe` in `CPSLib.Examples.EMSOFT22.Direct.Challenge` for its safety
claim.
-/
def freightProg (freight : Freight) (params : Parameters) (e : ℝ) (train : Train) : SetM Train :=
  taylorProg
    (params := freight.parameters params)
    (track := freight.track)
    (e := e)
    (train := train)

end

end EMSOFT22.Direct
