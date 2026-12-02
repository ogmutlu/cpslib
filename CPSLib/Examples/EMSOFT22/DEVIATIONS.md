# EMSOFT22: differences from the paper

The Lean models (`Model.lean`) and statements (`Challenge.lean`) transcribe Kabra, Mitsch and
Platzer, *Verified Train Controllers for the Federal Railroad Administration Train Kinematics
Model*, EMSOFT 2022 / IEEE TCAD 41(11). The authors' KeYmaera X artifacts
(`keymaera/EMSOFT22/keYmaeraX/`) hold the proved versions of Theorems IV.1, V.1–V.3 and
Corollary VI.1. Where the printed equations and the artifacts differ, Lean follows the
artifacts, unless noted otherwise below.

## Models

| Item | Paper | Artifact | Lean |
|---|---|---|---|
| Slope-and-curve stopping distance (8) | Subtracts the braking-distance term | Adds it | As the artifact (`stopDistSlope`). The printed sign is a misprint |
| Velocity bound (7) | `v4(t) = v0 + (al + ās + āc)·T` | — | `upperVelocity` is the bound at the end of the period, `v0 + (amax + ās + āc)·T`. The printed `v4(t)` with `T` is a misprint for `v4(T)` |
| Air-brake deceleration (10)–(12) | `bmax - ms + ab`; the ODE before (10) also drops the minus: `v' = bmax - ms + ab` | `bmax - ms - ab` (`ab ≤ 0` while braking) | As the artifact (`buildupStoppingTime`, `brakeDistAir`). The printed signs are misprints |
| Stopping time `tp` (11), Model 3 | No square root around the discriminant | `abs(discriminant^(1/2))` | As the artifact: `\|Real.sqrt …\|`. The missing root is a misprint; the absolute value is redundant but kept |
| Model 3 modes | Line 2: `ta ≥ tp`; line 3: `ta ≤ tp` | — | Modes named by what happens first: `saturationFirst` is `ta ≤ tp`, `stopFirst` is `ta ≥ tp`. Same three modes |
| Model 3 dynamics | Each mode is "Model 2 & …": the ODE with `max(ab, abmax)` in all three modes | The `max` is resolved per mode: `abmax` in the saturated mode, `ab` in the two buildup modes | As the paper: `splitDynamics` evolves `motionODE` in every mode. Same flows as the artifact: each mode's domain fixes which branch of the `max` applies |
| Model 3 bookkeeping | — | `airBrake0 := airBrake` before the inner mode loop | Kept as `Train.ab0`, set only by `airBrakeProg` |
| Taylor guard (14) | `0 ≤` acceleration with the upper slope and curve bounds | `0 <` acceleration with the actual slope and curve at full throttle | As the artifact (`stopDistGuardedTaylor`) |
| Taylor fallback (15) | `stopDist_s` | Air-brake-aware stopping distance | As the artifact: `stopDistAir` |
| Taylor test (15), Model 4 | A formula `stopDist_tp`, so Model 4 repeats the control loop instead of using `α(stopDist)` | The same disjunction, written into the test | One distance: `stopDistGuardedTaylor` is `min` of the fallback and the Taylor estimate under the guard, and the fallback otherwise. `stopDistGuardedTaylor < e - p` is equivalent to the disjunction, so `taylorProg` reuses Model 1 |
| FRA instantiation, Model 5 | Unit-neutral forces divided by `m_T` | Feet and seconds, `w = mass·gravity/2000` in tons, Davis speed terms converted by `3600/5280` from mph | As the artifact (`Freight.parameters`, `Freight.track`) |

## Statements

| Item | Paper | Artifact | Lean |
|---|---|---|---|
| Track maps | Unspecified functions | Uninterpreted function symbols | Adds `Track.Smooth` / `Freight.Smooth` (`ContDiff ℝ ∞`), the interpretation dL assumes |
| Track change (9) | `∀x' ∀x (\|a_s'\| ≤ x'·hmax)`, same for curve | Same (`limitedTrackChange`). Its proof instantiates `x'` only with the train's speed (`trainPos' = vel`, `vel ≥ 0`) | Adds `0 ≤ x'` (`LimitedTrackChange`). Without it, a negative `x'` forces `hmax = ccft = 0` and constant slope and curve maps, which Section V-A does not intend. The artifact's proof never needs a negative `x'` |
| Constants (9) | `amax - ms + mc > 0` | Also `amax - ms > 0` | As the artifact (`TrackBounds`). The extra condition is redundant |
| Postcondition | `e - p > 0` | Same | `WithinAuthority` |
