# EMSOFT22: differences from the paper

The Lean definitions (`Defs.lean`), models (`Direct/Model.lean`) and statements
(`Direct/Challenge.lean`) transcribe Kabra, Mitsch and Platzer, *Verified Train Controllers for
the Federal Railroad Administration Train Kinematics Model*, EMSOFT 2022 / IEEE TCAD 41(11). The
authors' KeYmaera X artifacts (`keymaera/EMSOFT22/keYmaeraX/`) hold the proved versions of
Theorems IV.1, V.1–V.3 and Corollary VI.1. Where the printed equations and the KYX artifacts differ,
Lean follows the KYX artifacts, unless noted otherwise below.

`Structured/` states the same controllers as hybrid models and claims more than the paper:
the claims are `Verified`, so runs also continue in time, and `Structured/Sanity/` claims that
free driving and holding can be taken (`CanReach`) and that the stopping-distance test is needed
(`ControllerNeeded`). Its differences from the paper's models are listed at the end.

## Models

| Item | Paper | KYX artifact | Lean |
|---|---|---|---|
| Slope-and-curve stopping distance (8) | Subtracts the braking-distance term | Adds it | As the KYX artifact (`stopDistSlope`). The printed sign is a misprint |
| Velocity bound (7) | `v4(t) = v0 + (al + ās + āc)·T`, used in (8) with `al = amax` | The bound at the end of the period: `upperVel(a0, vel, …) = vel + (a0 + maxSlopeAcc + maxCurveAcc)·T` | As the KYX artifact (`upperVelocity`). The printed `v4(t)` with `T` is a misprint for `v4(T)` |
| Air-brake deceleration (10)–(12) | `bmax - ms + ab`; the ODE before (10) also drops the minus: `v' = bmax - ms + ab` | `bmax - ms - ab` (`ab ≤ 0` while braking) | As the KYX artifact (`buildupStoppingTime`, `brakeDistAir`). The printed signs are misprints |
| Stopping time `tp` (11), Model 3 | No square root around the discriminant | `abs(discriminant^(1/2))` | As the KYX artifact: `\|Real.sqrt …\|`. The missing root is a misprint; the absolute value is redundant but kept |
| Model 3 modes | Line 2: `ta ≥ tp`; line 3: `ta ≤ tp` | — | Modes named by what happens first: `saturationFirst` is `ta ≤ tp`, `stopFirst` is `ta ≥ tp`. Same three modes |
| Model 3 dynamics | Each mode is "Model 2 & …": the ODE with `max(ab, abmax)` in all three modes | The `max` is resolved per mode: `abmax` in the saturated mode, `ab` in the two buildup modes | As the paper: `splitDynamics` evolves `motionODE` in every mode. Same flows as the KYX artifact: each mode's domain fixes which branch of the `max` applies |
| Model 3 bookkeeping | — | `airBrake0 := airBrake` before the inner mode loop | Kept as `Train.ab0`, set only by `airBrakeProg` |
| Taylor guard (14) | `0 ≤` acceleration with the upper slope and curve bounds | `0 <` acceleration with the actual slope and curve at full throttle | As the KYX artifact (`stopDistGuardedTaylor`) |
| Taylor fallback (15) | `stopDist_s` | Air-brake-aware stopping distance | As the KYX artifact: `stopDistAir` |
| Taylor test (15), Model 4 | A formula `stopDist_tp`, so Model 4 repeats the control loop instead of using `α(stopDist)` | The same disjunction, written into the test | One distance: `stopDistGuardedTaylor` is `min` of the fallback and the Taylor estimate under the guard, and the fallback otherwise. `stopDistGuardedTaylor < e - p` is equivalent to the disjunction, so `taylorProg` reuses Model 1 |
| FRA instantiation, Model 5 | Unit-neutral forces divided by `m_T` | Feet and seconds, `w = mass·gravity/2000` in tons, Davis speed terms converted by `3600/5280` from mph | As the KYX artifact (`Freight.parameters`, `Freight.track`) |

## Statements

| Item | Paper | KYX artifact | Lean |
|---|---|---|---|
| Track maps | Arbitrary functions (Section IV-A) | Uninterpreted function symbols, which dL interprets as smooth | Arbitrary functions, without smoothness. The proofs bound slope and curve through the distance travelled instead of by differential invariants, so they also cover track maps with corners, such as the curve acceleration averaged over a train entering a curve (footnote 2; `curveEntry_taylor_safe` in `Extra/trackChange.lean`) |
| Track change (9) | `∀x' ∀x (\|a_s'\| ≤ x'·hmax)`, same for curve | Same (`limitedTrackChange`). Its proof instantiates `x'` only with the train's speed (`trainPos' = vel`, `vel ≥ 0`) | The bound per unit length of Section V-A, without derivatives: `\|slope x - slope y\| ≤ hmax·\|x - y\|` (`GradualTrack`). It implies Eq. (9) restricted to `0 ≤ x'`, and for differentiable maps is equivalent to it (`EMSOFT22.TrackChange.limitedTrackChange_iff_gradual` in `Extra/trackChange.lean`). Over all `x'`, a negative `x'` forces `hmax = ccft = 0` and constant slope and curve maps (`constant_of_printed`), which Section V-A does not intend. The KYX artifact's proof never needs a negative `x'` |
| Constants (9) | `amax - ms + mc > 0` | Also `amax - ms > 0` | As the KYX artifact (`TrackBounds`). The extra condition is redundant |
| Dynamics of Theorems V.2, V.3 | Model 3. Section V-D argues informally that the mode split does not change the motion, since braking changes mode at most once | Model 3 only | Both. `air_brake_safe` and `taylor_safe` use Model 3 (`splitDynamics`), as the KYX artifact. `air_brake_model2_safe` and `taylor_model2_safe` use Model 2 (`dynamics`), so they need no argument about the split. The split also applies to free driving, where the speed can cross the boundary between the two buildup modes any number of times, which the paper's argument does not cover. The Model 2 proofs split braking at the saturation time and never use the `ta`/`tp` comparison of the two buildup modes |
| Postcondition | `e - p > 0` | Same | `WithinAuthority` |

## The hybrid models (`Structured/`)

| Item | Paper | Lean |
|---|---|---|
| Dynamics of Theorems V.2, V.3 | Model 3 | Model 2 only, as `air_brake_model2_safe` and `taylor_model2_safe` of `Direct/Challenge.lean`. The mode split is a proof device; Model 2 is the train's motion |
| Bookkeeping `ab0` | Set before Model 3's inner loop | Left out: no model reads it, only the proof of Theorem V.2 for Model 3 does |
| Stopped train | Assumed informally to stay stopped | An explicit decision `.hold`, allowed only at `v = 0`. Without it a train standing closer to `e` than its stopping distance could only brake, braking at `v = 0` has no flow of positive length, and time could not pass |
| Claims | Safety | `Verified`: safety, continuation of every run, and nontrivial pre- and postconditions. Continuation needs `GradualTrack`, also for Theorem IV.1, whose safety needs only `Bounds` |
| Free driving and holding | Not stated | `CanReach` for every controller: whenever on a run the stopping distance fits before `e`, the train can drive with any acceleration in `[-bmax, amax)`; whenever it is stopped, it can hold |
| Stopping-distance test | Not stated | `ControllerNeeded` for every controller: without the test (`uncheckedController`), a train at rest just before `e` drives past it. Assumes `TrackBounds`, also for Theorem IV.1: on a track that climbs everywhere more steeply than the locomotive pulls, every train stops before `e`, with or without the test |

```
-- deriving ODEState automatically generates:
-- /-- A train state is the tuple `(p, v, ab)` of its fields. ODEs on `TrainState`, their
-- derivatives and its topology are those of `ℝ × ℝ × ℝ` (`CPSLib.Core.State`). -/
-- instance : ODEState TrainState (ℝ × ℝ × ℝ) where
--   toFields s := (s.p, s.v, s.ab)
--   ofFields := fun (p, v, ab) => { p, v, ab }
--   ofFields_toFields _ := rfl

-- /-! The fields are continuous in the topology of the tuple, for `fun_prop`. -/

-- @[fun_prop] theorem TrainState.continuous_p : Continuous TrainState.p :=
--   (continuous_induced_dom (f := (ODEState.toFields : TrainState → _))).fst

-- @[fun_prop] theorem TrainState.continuous_v : Continuous TrainState.v :=
--   (continuous_induced_dom (f := (ODEState.toFields : TrainState → _))).snd.fst

-- @[fun_prop] theorem TrainState.continuous_ab : Continuous TrainState.ab :=
--   (continuous_induced_dom (f := (ODEState.toFields : TrainState → _))).snd.snd
```