import CPSLib.Examples.EMSOFT22.Model

/-!
# Safety Specifications for the EMSOFT22 Train Controllers

Every controller keeps the train strictly before the end of its movement authority `e`,
after any finite number of control cycles. The controllers differ in their stopping
estimates, and the more refined ones need more assumptions about the track.
-/

open CPSLib

namespace EMSOFT22

/--
Assumptions on the constants and track maps shared by all controllers: the locomotive
can accelerate, the brakes overcome the steepest downhill slope `ms`, Davis resistance
decelerates, air brakes decelerate and build up, slope is bounded by `ms`, and curves
only decelerate. Smoothness makes dL's interpretation of the uninterpreted track maps
explicit. (see Eq. (6))
-/
@[reducible]
def Bounds (params : Parameters) (track : Track) : Prop :=
  0 < params.amax ∧ 0 < params.bmax ∧ params.a1 < 0 ∧ params.a2 < 0 ∧
    0 ≤ params.ms ∧ 0 < params.T ∧ 0 < params.bmax - params.ms ∧
    params.abmax < 0 ∧ params.mp < 0 ∧
    (∀ p, |track.slope p| ≤ params.ms) ∧ (∀ p, track.curve p ≤ 0) ∧ track.Smooth

/--
Track changes are gradual: while the train moves at speed `x' ≥ 0`, slope and curve change
at a rate of at most `hmax * x'` and `ccft * x'`. (see Eq. (9))

The paper and the artifact quantify over all `x'`, including negative ones. That forces
`hmax = ccft = 0` and constant track maps. The artifact's proof only uses the premise with
`x'` the train's speed, which is nonnegative, so `0 ≤ x'` is added here. In dL, the
differential `(slope(x))'` of a smooth map is `deriv slope x * x'`.
-/
@[reducible]
def LimitedTrackChange (params : Parameters) (track : Track) : Prop :=
  (∀ x' x : ℝ, 0 ≤ x' → |deriv track.slope x * x'| ≤ params.hmax * x') ∧
    (∀ x' x : ℝ, 0 ≤ x' → |deriv track.curve x * x'| ≤ params.ccft * x')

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
    (∀ p, params.mc ≤ track.curve p) ∧ LimitedTrackChange params track

/--
The train initially moves forward with released air brakes, and could stop before `e`
by braking immediately, according to the braking distance `brakeDist`. (see Eq. (6))
-/
@[reducible]
def Initial (brakeDist : ℝ → ℝ) (e : ℝ) (train : Train) : Prop :=
  0 ≤ train.v ∧ train.ab = 0 ∧ train.mb = 0 ∧ brakeDist train.v < e - train.p

/-- The train is strictly before the end of its movement authority. -/
@[reducible]
def WithinAuthority (e : ℝ) (train : Train) : Prop := 0 < e - train.p

/-!
## Theorem IV.1: The Conservative Controller
-/

/--
The conservative controller keeps the train within its movement authority, even though
its stopping estimate ignores most of the forces of the actual motion.
See Theorem IV.1 and `IV_I_conservative.kyx`.
-/
theorem conservative_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      Bounds params track → Initial (brakeDistConservative params) e train →
        ∀ res ∈ SetM.run (conservativeProg params track e train),
          WithinAuthority e res := sorry

/-!
## Theorem V.1: Exploiting Track Slope and Curve
-/

/--
The slope-and-curve controller keeps the train within its movement authority, assuming
gradual track changes. See Theorem V.1 and `V_I_slopecurve.kyx`.
-/
theorem slope_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (brakeDistConservative params) e train →
        ∀ res ∈ SetM.run (slopeProg params track e train),
          WithinAuthority e res := sorry

/-!
## Theorem V.2: Exploiting Air Brakes
-/

/--
The air-brake controller keeps the train within its movement authority, under the
mode-split Model 3 dynamics. Accounting for air brakes permits the tighter initial
braking margin. See Theorem V.2 and `V_II_airbrakes.kyx`.
-/
theorem air_brake_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (fun v => brakeDistAir params v 0) e train →
        ∀ res ∈ SetM.run (airBrakeProg params track e train),
          WithinAuthority e res := sorry

/-!
## Theorem V.3: Exploiting Resistance
-/

/--
The Taylor controller keeps the train within its movement authority, with the artifact's
guarded Taylor test and fallback. See Theorem V.3 and `V_III_taylor.kyx`.
-/
theorem taylor_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (fun v => brakeDistAir params v 0) e train →
        ∀ res ∈ SetM.run (taylorProg params track e train),
          WithinAuthority e res := sorry

/-!
## Corollary VI.1: The FRA Freight Train
-/

/--
The freight train controller keeps the train within its movement authority, after
substituting the FRA force coefficients and track maps.

As in the artifact, the bounds and the initial margin are assumed for the instantiated
model; the signs of the physical coefficients alone do not establish these track and
braking assumptions. See Corollary VI.1 and `VI_I_taylor_freight.kyx`.
-/
theorem freight_safe :
    ∀ (freight : Freight) (params : Parameters) (e : ℝ) (train : Train),
      freight.Smooth → TrackBounds (freight.parameters params) freight.track →
        Initial (fun v => brakeDistAir (freight.parameters params) v 0) e train →
          ∀ res ∈ SetM.run (freightProg freight params e train),
            WithinAuthority e res := sorry

end EMSOFT22
