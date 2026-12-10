import CPSLib.Examples.EMSOFT22.Structured.Model

/-!
# Verified claims for the EMSOFT22 train controllers, as hybrid models

Every controller is `Verified` from the initial states: runs keep the train strictly before the
end of its movement authority `e` (safety), every run can go on in time (continuation), and the
precondition and postcondition are not trivial. The more refined controllers need more
assumptions about the track (`Bounds`, `TrackBounds` in `CPSLib.Examples.EMSOFT22.Defs`).
Continuation needs track maps that change gradually (`GradualTrack`), which `TrackBounds`
includes.
-/

open CPSLib

namespace EMSOFT22.Structured

/-! ## Specifications -/

/-- The train is strictly before the end of its movement authority `e`. -/
def WithinAuthority (e : ℝ) : TrainState → Prop
  | { p, .. } => 0 < e - p

/-- The train moves forward with released air brakes, and braking now it stops before `e`
according to the braking distance `brakeDist`. -/
def Initial (brakeDist : ℝ → ℝ) (e : ℝ) : TrainState → Prop
  | { p, v, ab } => 0 ≤ v ∧ ab = 0 ∧ brakeDist v < e - p

/-! ## Verified claims -/

/-- Theorem IV.1 as a verified claim, on a track with gradual changes. -/
theorem conservative_verified (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : Bounds params track) (hGradual : GradualTrack params track) :
    (conservative params track hT e).Verified
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (post := fun x => WithinAuthority e x.state) where
  safe := sorry
  timeLockFree := sorry
  nontrivial := sorry

/-- Theorem V.1 as a verified claim. -/
theorem slope_verified (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (slope params track hT e).Verified
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (post := fun x => WithinAuthority e x.state) where
  safe := sorry
  timeLockFree := sorry
  nontrivial := sorry

/-- Theorem V.2 with Model 2's dynamics as a verified claim. -/
theorem airBrake_verified (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (airBrake params track hT e).Verified
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (post := fun x => WithinAuthority e x.state) where
  safe := sorry
  timeLockFree := sorry
  nontrivial := sorry

/-- Theorem V.3 with Model 2's dynamics as a verified claim. -/
theorem taylor_verified (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (taylor params track hT e).Verified
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (post := fun x => WithinAuthority e x.state) where
  safe := sorry
  timeLockFree := sorry
  nontrivial := sorry

/-- Corollary VI.1 as a verified claim. -/
theorem freight_verified (freight : Freight) (params : Parameters) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds (freight.parameters params) freight.track) :
    (EMSOFT22.Structured.freight freight params hT e).Verified
      (pre := fun x => Initial (fun v => brakeDistAir (freight.parameters params) v 0) e x.state)
      (post := fun x => WithinAuthority e x.state) where
  safe := sorry
  timeLockFree := sorry
  nontrivial := sorry

end EMSOFT22.Structured
