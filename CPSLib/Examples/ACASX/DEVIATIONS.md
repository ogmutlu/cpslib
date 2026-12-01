# ACASX: differences from the paper

The Lean models (`Model.lean`) and statements (`Challenge.lean`) transcribe Jeannin, Ghorbal,
Kouskoulas, Schmidt, Gardner, Mitsch and Platzer, *A Formally Verified Hybrid System for Safe
Advisories in the Next-Generation Airborne Collision Avoidance System*, STTT 19(6), 2017. The
artifacts are in `keymaera/ACASX/`: `acasx.kyx` (Theorem 1) and `acasxtwosided.kyx` (Theorem 3)
from the KeYmaera X projects repository, and from the journal supplement
`safe_delay_implicit.kyx` (Theorem 2), `bounded_implicit.kyx` (Theorem 4) and
`AcasXSafeable.scala` (Theorem 5). Where the printed equations and the artifacts differ, Lean
follows the artifacts, unless noted otherwise below.

Lemmas 1–6 and Proposition 1 are in `ExplicitFormulations/`; see `lemmata_4-5-6.md` there.

## Notation

- The advisory sense `w ∈ {-1, 1}` is a `Direction` (`up` is `w = 1`, `down` is `w = -1`).
  The artifacts call `w = 1` `wLo` and `w = -1` `wUp`, after the kind of velocity bound.
- Variables follow the paper (`v`, `vlo`, `vup`, `alo`, `aup`), not the artifacts
  (`dhd`/`dho`, `dhf`, `dhfM`, `a`/`ar`, `aM`).
- The horizon is a `TimeHorizon`: `unlimited`, or `bounded` by a nonnegative `Duration`. The paper
  and artifacts encode unbounded time as a negative `ε` (`tl < 0`).
- The implicit regions drop the quantified `rn` and use `rv * t` directly.
- The display assignments `advisory := (w, vlo)` and `advisory := COC` are omitted. The advisory
  is part of the returned state; COC is the delay choice `d := δ + ε`.

## Models

| Model | Paper | Artifact | Lean |
|---|---|---|---|
| 1 (immediate), nominal trajectory (2b) | `hn = vlo·t - (vlo - v)²/(2·ar)` | — | Uses `A` from Fig. 3: `- w·max(0, w(vlo - v))²/(2·alo)`. The printed `ar` and missing `w` are misprints |
| 2 (delayed), region `D_impl` (Fig. 5) | Resolution part `A(…, v, …)` starts with the original velocity `v` | Starts with the delayed velocity `vd`, as the text of Section 4.2 describes | As the artifact (`DelayedSafeFor`). The printed `v` is a misprint |
| 3 (two-sided), upper domain | Eq. (5): `w·v ≤ w·vup ∧ w·a ≤ aup`; the text writes `w·vlo ≤ w·vup` | As Eq. (5) | As Eq. (5) (`IsSatisfiedUp`). The text's `vlo` is a misprint |
| 4 (bounded), program | Eq. (8): nested loops; each outer iteration selects a new advisory and resets the clock | One loop: retain the advisory (`?true`) or select one and reset the clock | As the paper (`clockedResponseProg`). The initial advisory is replaced before any flight |
| 4 (bounded), lower region (Fig. 10) | `w(h - hn) < hp` | `w·h < w·ho - hp` | As the artifact. The printed sign is a misprint |
| 4 (bounded), regions (Fig. 10) | `L^ε_impl` and `U^ε_impl` quantify `tn` but apply `A(t, hn, …)` | Trajectory at the quantified time | Uses `tn` (`LoSafeForWithin`, `UpSafeForWithin`). The printed `t` is a misprint |
| 5 (safeable), program | Eq. (9): nested loops, as Model 4 | One loop, as Model 4's artifact | As the paper, sharing Model 4's program |
| 5 (safeable), endpoint heights (Fig. 12) | Accelerating branch: `hex = w·a/2·ε² + vlo·ε` (lower), `+ vup·ε` (upper) | `+ v·ε` in both, matching the nominal trajectories | As the artifact (`EndpointLo`, `EndpointUp`). The printed `vlo`/`vup` are misprints |
| 5 (safeable), endpoint time | Full horizon `ε` | Remaining time `tl - to` | As the artifact: `duration - t` |

## Statements

| Theorem | Paper | Artifact | Lean |
|---|---|---|---|
| 1: postcondition | No NMAC | No NMAC and `L_impl` | As the artifact (`immediate_safe`) |
| 2: postcondition | No NMAC | No NMAC and `D_impl` | As the artifact (`delayed_safe`), with the returned delay `d` |
| 4: assumptions | `aup ≥ alo` | `aup > 0` only | As the artifact (`bounded_safe`) |
| 4: initial state | Region for the full horizon (clock `0`) | Any clock `to ≤ tl`, region for the remaining time `tl - to` | As the artifact. Clock `0` recovers the paper |
| 4: postcondition | No NMAC | No NMAC, the clock bound, and the region for the remaining time | As the artifact |
| 5: initial state | Safeable for the full horizon (clock `0`) | Any clock `to ≤ tl`, safeable for the remaining time | As the artifact (`safeable_safe`). Clock `0` recovers the paper |
| 5: postcondition | No NMAC | No NMAC, the clock bound, and the safeable region | As the artifact. A preservation theorem; it does not claim that a safeable advisory always exists |
