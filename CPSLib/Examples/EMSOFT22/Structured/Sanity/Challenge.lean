import CPSLib.Examples.EMSOFT22.Structured.Challenge

/-!
# Verified Train Controllers (EMSOFT22): sanity claims of the hybrid models

The `Verified` claims of `Structured/Challenge.lean` say that no run leaves the movement
authority. They would also hold for a controller that never lets the train drive, or for one
whose test never matters. The claims here rule both out, for each of the five controllers:
- `CanReach`, free driving: whenever on a run the stopping distance fits before `e`
  (`Fits`), the controller can let the train drive with any acceleration in `[-bmax, amax)`.
- `CanReach`, holding: whenever on a run the train is stopped, it can hold.
- `ControllerNeeded`: the stopping-distance test is needed. Without it
  (`uncheckedController`), a train at rest just before `e` drives past it.

Each claim makes the assumptions of the controller's `Verified` claim. The test claims of the
conservative controller assume `TrackBounds` as well, as the other controllers do: the locomotive
overcomes the steepest uphill slope and curve, so a train at rest can start. Without that, a
track that climbs everywhere more steeply than the locomotive pulls stops every train before
`e`, with or without the test.
-/

open CPSLib

namespace EMSOFT22.Structured

noncomputable section

/-! ## Specifications -/

/-- The stopping distance `stopDist` fits before the end of movement authority `e`: the test of
free driving passes. -/
def Fits (stopDist : ℝ → ℝ → ℝ) (e : ℝ) : TrainState → Prop
  | { p, v, .. } => stopDist p v < e - p

/-- The train is stopped. -/
def Stopped : TrainState → Prop
  | { v, .. } => v = 0

/-- Model 1's control cycle without the stopping-distance test: drive with any acceleration in
`[-bmax, amax)`, brake, or hold a stopped train. -/
def uncheckedController (params : Parameters) : Controller Unit TrainState Decision :=
  fun _ _ { v, .. } _ => do
    let free ← choose Bool
    if free then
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

/-! ## Theorem IV.1: the conservative controller -/

/-- Whenever on a run the conservative stopping distance fits, the train can drive with `al`. -/
theorem conservative_canReach_drive (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : Bounds params track) (hGradual : GradualTrack params track) (al : ℝ)
    (hal : -params.bmax ≤ al ∧ al < params.amax) :
    (conservative params track hT e).CanReach
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (condition := fun x => Fits (fun _ v => stopDistConservative params v) e x.state)
      (goal := fun x => x.command = .drive al) := sorry

/-- Whenever on a run the train is stopped, it can hold. -/
theorem conservative_canReach_hold (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : Bounds params track) (hGradual : GradualTrack params track) :
    (conservative params track hT e).CanReach
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (condition := fun x => Stopped x.state)
      (goal := fun x => x.command = .hold) := sorry

/-- Without its stopping-distance test, the conservative controller can drive past `e`. -/
theorem conservative_testNeeded (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : TrackBounds params track) :
    (conservative params track hT e).ControllerNeeded
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (post := fun x => WithinAuthority e x.state)
      (relaxed := uncheckedController params) := sorry

/-! ## Theorem V.1: the slope-and-curve controller -/

/-- Whenever on a run the slope-and-curve stopping distance fits, the train can drive with
`al`. -/
theorem slope_canReach_drive (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) (al : ℝ) (hal : -params.bmax ≤ al ∧ al < params.amax) :
    (slope params track hT e).CanReach
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (condition := fun x => Fits (stopDistSlope params track) e x.state)
      (goal := fun x => x.command = .drive al) := sorry

/-- Whenever on a run the train is stopped, it can hold. -/
theorem slope_canReach_hold (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (slope params track hT e).CanReach
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (condition := fun x => Stopped x.state)
      (goal := fun x => x.command = .hold) := sorry

/-- Without its stopping-distance test, the slope-and-curve controller can drive past `e`. -/
theorem slope_testNeeded (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (slope params track hT e).ControllerNeeded
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (post := fun x => WithinAuthority e x.state)
      (relaxed := uncheckedController params) := sorry

/-! ## Theorem V.2: the air-brake controller -/

/-- Whenever on a run the air-brake-aware stopping distance fits, the train can drive with
`al`. -/
theorem airBrake_canReach_drive (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : TrackBounds params track) (al : ℝ)
    (hal : -params.bmax ≤ al ∧ al < params.amax) :
    (airBrake params track hT e).CanReach
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (condition := fun x => Fits (stopDistAir params track) e x.state)
      (goal := fun x => x.command = .drive al) := sorry

/-- Whenever on a run the train is stopped, it can hold. -/
theorem airBrake_canReach_hold (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : TrackBounds params track) :
    (airBrake params track hT e).CanReach
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (condition := fun x => Stopped x.state)
      (goal := fun x => x.command = .hold) := sorry

/-- Without its stopping-distance test, the air-brake controller can drive past `e`. -/
theorem airBrake_testNeeded (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (airBrake params track hT e).ControllerNeeded
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (post := fun x => WithinAuthority e x.state)
      (relaxed := uncheckedController params) := sorry

/-! ## Theorem V.3: the Taylor controller -/

/-- Whenever on a run the guarded Taylor stopping distance fits, the train can drive with
`al`. -/
theorem taylor_canReach_drive (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) (al : ℝ) (hal : -params.bmax ≤ al ∧ al < params.amax) :
    (taylor params track hT e).CanReach
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (condition := fun x => Fits (stopDistGuardedTaylor params track) e x.state)
      (goal := fun x => x.command = .drive al) := sorry

/-- Whenever on a run the train is stopped, it can hold. -/
theorem taylor_canReach_hold (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (taylor params track hT e).CanReach
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (condition := fun x => Stopped x.state)
      (goal := fun x => x.command = .hold) := sorry

/-- Without its stopping-distance test, the Taylor controller can drive past `e`. -/
theorem taylor_testNeeded (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (taylor params track hT e).ControllerNeeded
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (post := fun x => WithinAuthority e x.state)
      (relaxed := uncheckedController params) := sorry

/-! ## Corollary VI.1: the freight train -/

/-- Whenever on a run the freight train's guarded Taylor stopping distance fits, it can drive
with `al`. -/
theorem freight_canReach_drive (freight : Freight) (params : Parameters) (hT : 0 < params.T)
    (e : ℝ) (hBounds : TrackBounds (freight.parameters params) freight.track) (al : ℝ)
    (hal : -(freight.parameters params).bmax ≤ al ∧ al < (freight.parameters params).amax) :
    (EMSOFT22.Structured.freight freight params hT e).CanReach
      (pre := fun x => Initial (fun v => brakeDistAir (freight.parameters params) v 0) e x.state)
      (condition := fun x =>
        Fits (stopDistGuardedTaylor (freight.parameters params) freight.track) e x.state)
      (goal := fun x => x.command = .drive al) := sorry

/-- Whenever on a run the freight train is stopped, it can hold. -/
theorem freight_canReach_hold (freight : Freight) (params : Parameters) (hT : 0 < params.T)
    (e : ℝ) (hBounds : TrackBounds (freight.parameters params) freight.track) :
    (EMSOFT22.Structured.freight freight params hT e).CanReach
      (pre := fun x => Initial (fun v => brakeDistAir (freight.parameters params) v 0) e x.state)
      (condition := fun x => Stopped x.state)
      (goal := fun x => x.command = .hold) := sorry

/-- Without its stopping-distance test, the freight train's controller can drive past `e`. -/
theorem freight_testNeeded (freight : Freight) (params : Parameters) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds (freight.parameters params) freight.track) :
    (EMSOFT22.Structured.freight freight params hT e).ControllerNeeded
      (pre := fun x => Initial (fun v => brakeDistAir (freight.parameters params) v 0) e x.state)
      (post := fun x => WithinAuthority e x.state)
      (relaxed := uncheckedController (freight.parameters params)) := sorry

end

end EMSOFT22.Structured
