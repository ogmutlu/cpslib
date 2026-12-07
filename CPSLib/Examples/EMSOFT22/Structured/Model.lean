import CPSLib.Examples.EMSOFT22.Defs
import CPSLib.Stdlib.Models
import CPSLib.Tactic.ShowHP

/-!
# Verified Train Controllers (EMSOFT22): the controllers as hybrid models

The five train controllers of EMSOFT22, written as simple time-triggered models of
`CPSLib.Stdlib.Models`. The physics, the stopping distances and the FRA instantiation are those
of `CPSLib.Examples.EMSOFT22.Defs`; only the control loop differs from the paper's programs in
`Direct/Model.lean`.

- There is no context, so `K` is `Unit`.
- The state that evolves is `(p, v, ab)`: position, velocity and the unsaturated air-brake
  acceleration. The cycle clock `t` of `Direct/Model.lean` is the model's time since the
  decision.
- The command is a `Decision`: drive with a locomotive acceleration, brake, or hold a stopped
  train. Free driving releases the air brakes, which is the reset. The decision fixes the
  locomotive acceleration `al` and the air-brake buildup rate `mb` of the ODE.
- `trainController` is Model 1's control cycle as one decision. The controllers differ only in
  their stopping distance, as in `Direct/Model.lean`.
- Model 2's dynamics make a simple time-triggered model (`trainModel`): a decision at least every
  `T`. All five controllers use it.

Differences from the paper's models (`Direct/Model.lean`):
- The air-brake and Taylor controllers run with Model 2's dynamics, not with Model 3's mode
  split, as in `air_brake_model2_safe` and `taylor_model2_safe` of `Direct/Challenge.lean`. The
  mode split is a proof device of the paper; Model 2 is the train's motion.
- The artifact's bookkeeping variable `ab0` is left out: no model reads it, only the proof of
  Theorem V.2 for Model 3 does.
- A stopped train can hold (`.hold`). The paper assumes informally that a stopped train stays
  stopped. Without the decision a train standing before `e`, closer than its stopping distance
  at standstill, could only brake, and braking at `v = 0` has no flow of positive length: time
  could not pass, and no claim would be `Verified`.
-/

open CPSLib

namespace EMSOFT22.Structured

noncomputable section

/-! ## The plant -/

/-- The state that evolves: position `p`, velocity `v`, and unsaturated air-brake acceleration
`ab`. -/
abbrev TrainState := ℝ × ℝ × ℝ

/-- What the controller decides in a cycle. -/
inductive Decision where
  /-- Free driving with locomotive acceleration `al`. The air brakes are released. -/
  | drive (al : ℝ)
  /-- Full service braking. The air brakes start building up. -/
  | brake
  /-- A stopped train stays stopped. -/
  | hold

/-- Model 2's train ODE under locomotive acceleration `al` and air-brake buildup rate `mb`:
`p' = v`, `v' = al + max(ab, abmax) + slope(p) + resistance(v) + curve(p)`, `ab' = mb`. -/
def trainODE (params : Parameters) (track : Track) (al mb : ℝ) : TrainState → TrainState
  | (p, v, ab) => (v, acceleration params track (al + max ab params.abmax) p v, mb)

/-- The train on its track. Driving with `al` leaves the air brakes as they are; braking applies
full service braking and builds up the air brakes at rate `mp`; holding keeps everything as it
is. The train never moves backwards. -/
def trainPlant (params : Parameters) (track : Track) :
    Plant Unit TrainState Decision (TrainState → TrainState) where
  dynamics _
    | .drive al => trainODE params track al 0
    | .brake => trainODE params track (-params.bmax) params.mp
    | .hold => fun _ => (0, 0, 0)
  domain _ := fun (_, v, _) => 0 ≤ v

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
  | .drive _, (p, v, _) => (p, v, 0)
  | .brake, s => s
  | .hold, s => s

/-! ## The control loop -/

/-- Model 1 with Model 2's dynamics: a decision at least every `T`, with the stopping distance
`stopDist`. The parameter fact `0 < T` is an argument, so the model exists only for a positive
period. -/
def trainModel (params : Parameters) (track : Track) (hT : 0 < params.T)
    (stopDist : ℝ → ℝ → ℝ) (e : ℝ) : SimpleTimeTriggeredModel (trainPlant params track) where
  period := ⟨params.T, hT⟩
  controller _ _ := fun (p, v, _) _ => trainController params stopDist e p v
  reset _ := release

/-! ## The five controllers -/

/-- Theorem IV.1: the conservative stopping distance of Eq. (4), with Model 2's dynamics. -/
def conservative (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ) :=
  trainModel
    (params := params)
    (track := track)
    (hT := hT)
    (stopDist := fun _ v => stopDistConservative params v)
    (e := e)

/-- Theorem V.1: the slope-and-curve stopping distance of Eq. (8), with Model 2's dynamics. -/
def slope (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ) :=
  trainModel
    (params := params)
    (track := track)
    (hT := hT)
    (stopDist := stopDistSlope params track)
    (e := e)

/-- Theorem V.2: the air-brake-aware stopping distance of Eq. (12), with Model 2's dynamics. -/
def airBrake (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ) :=
  trainModel
    (params := params)
    (track := track)
    (hT := hT)
    (stopDist := stopDistAir params track)
    (e := e)

/-- Theorem V.3: the guarded Taylor stopping distance of Eqs. (13)–(15), with Model 2's
dynamics. -/
def taylor (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ) :=
  trainModel
    (params := params)
    (track := track)
    (hT := hT)
    (stopDist := stopDistGuardedTaylor params track)
    (e := e)

/-- Corollary VI.1: the Taylor controller with the FRA forces and track maps. The FRA forces
leave the period `T` as it is. -/
def freight (freight : Freight) (params : Parameters) (hT : 0 < params.T) (e : ℝ) :=
  taylor
    (params := freight.parameters params)
    (track := freight.track)
    (hT := hT)
    (e := e)

#show_hp trainModel

end

end EMSOFT22.Structured
