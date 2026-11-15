import CPSLib.Examples.EMSOFT22.Model

/-!
# Safety specifications for the EMSOFT22 train controllers

Each target states the corresponding paper safety claim: every finite run stays
strictly before the end of movement authority. These are challenge statements,
not Lean proofs of the published results.
-/

open CPSLib

namespace EMSOFT22

/--
Common constant and track-map assumptions, Eq. (6) and `conditionsOnConsts`.
Smoothness makes dL's interpretation of uninterpreted function symbols explicit.
-/
@[reducible]
def Bounds (params : Parameters) (track : Track) : Prop :=
  0 < params.amax ∧ 0 < params.bmax ∧ params.a1 < 0 ∧ params.a2 < 0 ∧
    0 ≤ params.ms ∧ 0 < params.T ∧ 0 < params.bmax - params.ms ∧
    params.abmax < 0 ∧ params.mp < 0 ∧
    (∀ p, |track.slope p| ≤ params.ms) ∧ (∀ p, track.curve p ≤ 0) ∧ track.Smooth

/--
The artifact's `limitedTrackChange`, preserving both unrestricted real quantifiers.
For a smooth unary map, the differential term `(slope(x))'` evaluates to
`deriv slope x * x'`, and likewise for curvature. No sign restriction is added
to `x'`, and the right-hand side retains signed `x'` rather than its absolute value.
-/
@[reducible]
def LimitedTrackChange (params : Parameters) (track : Track) : Prop :=
  (∀ x' x : ℝ, |deriv track.slope x * x'| ≤ params.hmax * x') ∧
    (∀ x' x : ℝ, |deriv track.curve x * x'| ≤ params.ccft * x')

/--
Track-aware assumptions of `conditionsOnConsts` and `limitedTrackChange` in the
slope, air-brake, and Taylor artifacts. The signed differential-symbol quantifiers
are preserved through `LimitedTrackChange`, without replacing the artifact's premise.
-/
@[reducible]
def TrackBounds (params : Parameters) (track : Track) : Prop :=
  Bounds params track ∧ 0 < params.amax - params.ms ∧
    0 < params.amax - params.ms + params.mc ∧
    0 ≤ params.hmax ∧ params.mc ≤ 0 ∧ 0 ≤ params.ccft ∧
    (∀ p, params.mc ≤ track.curve p) ∧ LimitedTrackChange params track

/-- Initial nonnegative speed, released air brakes, and strict immediate braking margin. -/
@[reducible]
def Initial (brakeDist : ℝ → ℝ) (e : ℝ) (train : Train) : Prop :=
  0 ≤ train.v ∧ train.ab = 0 ∧ train.mb = 0 ∧ brakeDist train.v < e - train.p

/-- The safety postcondition in all five paper claims. -/
@[reducible]
def WithinAuthority (e : ℝ) (train : Train) : Prop := 0 < e - train.p

/-!
## Conservative controller
-/

/--
Theorem IV.1 / `IV_I_conservative.kyx`: conservative distance estimates suffice
for safety even though the continuous motion includes all FRA forces.
-/
theorem conservative_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      Bounds params track → Initial (brakeDistConservative params) e train →
        ∀ res ∈ SetM.run (conservativeProg params track e train),
          WithinAuthority e res := sorry

/-!
## Slope-and-curve controller
-/

/-- Theorem V.1 / `V_I_slopecurve.kyx`: track-aware estimates preserve safety. -/
theorem slope_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (brakeDistConservative params) e train →
        ∀ res ∈ SetM.run (slopeProg params track e train),
          WithinAuthority e res := sorry

/-!
## Air-brake controller
-/

/--
Theorem V.2 / `V_II_airbrakes.kyx`: accounting for air-brake buildup permits the
tighter initial margin and stopping estimate, with Model 3's mode-split dynamics.
-/
theorem air_brake_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (fun v => brakeDistAir params v 0) e train →
        ∀ res ∈ SetM.run (airBrakeProg params track e train),
          WithinAuthority e res := sorry

/-!
## Taylor controller and physical instantiation
-/

/-- Theorem V.3 / `V_III_taylor.kyx`, with the artifact's guarded Taylor test and fallback. -/
theorem taylor_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (fun v => brakeDistAir params v 0) e train →
        ∀ res ∈ SetM.run (taylorProg params track e train),
          WithinAuthority e res := sorry

/--
Corollary VI.1 / `VI_I_taylor_freight.kyx`: safety after substituting FRA force
coefficients and track maps. Bounds and initial margin are required on the
instantiated model, just as in the artifact; physical coefficient signs alone
do not establish these track and braking assumptions.
-/
theorem freight_safe :
    ∀ (freight : Freight) (params : Parameters) (e : ℝ) (train : Train),
      freight.Smooth → TrackBounds (freight.parameters params) freight.track →
        Initial (fun v => brakeDistAir (freight.parameters params) v 0) e train →
          ∀ res ∈ SetM.run (freightProg freight params e train),
            WithinAuthority e res := sorry

end EMSOFT22
