import CPSLib.Examples.EMSOFT22.Direct.Model

/-!
# Safety Specifications for the EMSOFT22 Train Controllers, as programs

Every controller keeps the train strictly before the end of its movement authority `e`,
after any finite number of control cycles. The controllers differ in their stopping
estimates, and the more refined ones need more assumptions about the track
(`Bounds`, `TrackBounds` in `CPSLib.Examples.EMSOFT22.Defs`).
-/

open CPSLib

namespace EMSOFT22.Direct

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
The Taylor controller keeps the train within its movement authority, with the KYX artifact's
guarded Taylor test and fallback. See Theorem V.3 and `V_III_taylor.kyx`.
-/
theorem taylor_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (fun v => brakeDistAir params v 0) e train →
        ∀ res ∈ SetM.run (taylorProg params track e train),
          WithinAuthority e res := sorry

/-!
## Theorems V.2 and V.3 with Model 2's Dynamics
-/

/--
The air-brake controller keeps the train within its movement authority under Model 2's
dynamics, the train ODE without the mode split. The paper proves Theorem V.2 for Model 3 and
argues informally that the mode split does not change the motion (Section V-D); this
statement needs no such argument.
-/
theorem air_brake_model2_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (fun v => brakeDistAir params v 0) e train →
        ∀ res ∈ SetM.run (airBrakeModel2Prog params track e train),
          WithinAuthority e res := sorry

/--
The Taylor controller keeps the train within its movement authority under Model 2's
dynamics, the train ODE without the mode split. (see Theorem V.3 and Section V-D)
-/
theorem taylor_model2_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (fun v => brakeDistAir params v 0) e train →
        ∀ res ∈ SetM.run (taylorModel2Prog params track e train),
          WithinAuthority e res := sorry

/-!
## Corollary VI.1: The FRA Freight Train
-/

/--
The freight train controller keeps the train within its movement authority, after
substituting the FRA force coefficients and track maps.

As in the KYX artifact, the bounds and the initial margin are assumed for the instantiated
model; the signs of the physical coefficients alone do not establish these track and
braking assumptions. See Corollary VI.1 and `VI_I_taylor_freight.kyx`.
-/
theorem freight_safe :
    ∀ (freight : Freight) (params : Parameters) (e : ℝ) (train : Train),
      TrackBounds (freight.parameters params) freight.track →
        Initial (fun v => brakeDistAir (freight.parameters params) v 0) e train →
          ∀ res ∈ SetM.run (freightProg freight params e train),
            WithinAuthority e res := sorry

end EMSOFT22.Direct
