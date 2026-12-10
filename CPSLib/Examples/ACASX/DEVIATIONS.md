# ACASX: differences from the paper

The Lean models (`Defs.lean`, `Direct/Model.lean`) and statements (`Direct/Challenge.lean`)
transcribe Jeannin, Ghorbal, Kouskoulas, Schmidt, Gardner, Mitsch and Platzer, *A Formally
Verified Hybrid System for Safe Advisories in the Next-Generation Airborne Collision Avoidance
System*, STTT 19(6), 2017. The
KYX artifacts are in `keymaera/ACASX/`: `acasx.kyx` (Theorem 1) and `acasxtwosided.kyx` (Theorem 3)
from the KeYmaera X projects repository, and from the journal supplement
`safe_delay_implicit.kyx` (Theorem 2), `bounded_implicit.kyx` (Theorem 4) and
`AcasXSafeable.scala` (Theorem 5). Where the printed equations and the KYX artifacts differ, Lean
follows the KYX artifacts, unless noted otherwise below.

Lemmas 1–6 and Proposition 1 are in `ExplicitFormulations/`; see `lemmata_4-5-6.md` there.

## Notation

- The advisory sense `w ∈ {-1, 1}` is a `Direction` (`up` is `w = 1`, `down` is `w = -1`).
  The KYX artifacts call `w = 1` `wLo` and `w = -1` `wUp`, after the kind of velocity bound.
- Variables follow the paper (`v`, `vlo`, `vup`, `alo`, `aup`), not the KYX artifacts
  (`dhd`/`dho`, `dhf`, `dhfM`, `a`/`ar`, `aM`).
- The horizon is a `TimeHorizon`: `unlimited`, or `bounded` by a nonnegative `Duration`. The paper
  and KYX artifacts encode unbounded time as a negative `ε` (`tl < 0`).
- The implicit regions drop the quantified `rn` and use `rv * t` directly.
- The display assignments `advisory := (w, vlo)` and `advisory := COC` are omitted. The advisory
  is part of the returned state; COC is the delay choice `d := δ + ε`.

## Models

| Model | Paper | KYX artifact | Lean |
|---|---|---|---|
| 1 (immediate), nominal trajectory (2b) | `hn = vlo·t - (vlo - v)²/(2·ar)` | — | Uses `A` from Fig. 3: `- w·max(0, w(vlo - v))²/(2·alo)`. The printed `ar` and missing `w` are misprints |
| 2 (delayed), region `D_impl` (Fig. 5) | Resolution part `A(…, v, …)` starts with the original velocity `v` | Starts with the delayed velocity `vd`, as the text of Section 4.2 describes | As the KYX artifact (`DelayedSafeFor`). The printed `v` is a misprint |
| 3 (two-sided), upper domain | Eq. (5): `w·v ≤ w·vup ∧ w·a ≤ aup`; the text writes `w·vlo ≤ w·vup` | As Eq. (5) | As Eq. (5) (`IsSatisfiedUp`). The text's `vlo` is a misprint |
| 4 (bounded), program | Eq. (8): nested loops; each outer iteration selects a new advisory and resets the clock | One loop: retain the advisory (`?true`) or select one and reset the clock | As the paper (`clockedResponseProg`). The initial advisory is replaced before any flight |
| 4 (bounded), lower region (Fig. 10) | `w(h - hn) < hp` | `w·h < w·ho - hp` | As the KYX artifact. The printed sign is a misprint |
| 4 (bounded), regions (Fig. 10) | `L^ε_impl` and `U^ε_impl` quantify `tn` but apply `A(t, hn, …)` | Trajectory at the quantified time | Uses `tn` (`LoSafeForWithin`, `UpSafeForWithin`). The printed `t` is a misprint |
| 5 (safeable), program | Eq. (9): nested loops, as Model 4 | One loop, as Model 4's KYX artifact | As the paper, sharing Model 4's program |
| 5 (safeable), endpoint heights (Fig. 12) | Accelerating branch: `hex = w·a/2·ε² + vlo·ε` (lower), `+ vup·ε` (upper) | `+ v·ε` in both, matching the nominal trajectories | As the KYX artifact (`EndpointLo`, `EndpointUp`). The printed `vlo`/`vup` are misprints |
| 5 (safeable), endpoint time | Full horizon `ε` | Remaining time `tl - to` | As the KYX artifact: `duration - t` |

## Statements

| Theorem | Paper | KYX artifact | Lean |
|---|---|---|---|
| 1: postcondition | No NMAC | No NMAC and `L_impl` | As the KYX artifact (`immediate_safe`) |
| 2: postcondition | No NMAC | No NMAC and `D_impl` | As the KYX artifact (`delayed_safe`), with the returned delay `d` |
| 4: assumptions | `aup ≥ alo` | `aup > 0` only | As the KYX artifact (`bounded_safe`) |
| 4: initial state | Region for the full horizon (clock `0`) | Any clock `to ≤ tl`, region for the remaining time `tl - to` | As the KYX artifact. Clock `0` recovers the paper |
| 4: postcondition | No NMAC | No NMAC, the clock bound, and the region for the remaining time | As the KYX artifact |
| 5: initial state | Safeable for the full horizon (clock `0`) | Any clock `to ≤ tl`, safeable for the remaining time | As the KYX artifact (`safeable_safe` in `Direct/`). Clock `0` recovers the paper |
| 5: postcondition | No NMAC | No NMAC, the clock bound, and the safeable region | As the KYX artifact. A preservation theorem; it does not claim that a safeable advisory always exists |

## The hybrid models (`Structured/`)

| Item | Paper | Lean |
|---|---|---|
| Pilot's acceleration | `a := *` after the advisory choice, then an evolution whose domain requires that `a` follows the advisory | Part of the command: the controller picks the advisory, then the pilot an acceleration that follows it at the decision. The same runs remain: an acceleration that does not follow the advisory has no evolution in the paper. Without the test a decision could have no flow, and no claim would be `Verified` |
| Delay and clock | Program variables, `d' = -1` and `t' = 1` | State components beside the encounter. The command records the value from the decision on (the running one if the advisory is kept), and `reset` writes it into the state |
| Model 2 domain | `d ≤ 0 → compliant` | Its closure `0 ≤ d ∨ compliant`. A flow under an acceleration that does not follow the advisory may reach `d = 0`, where the paper's domain stops it just before. Triggered models require closed domains, so that no run misses a boundary |
| Model 2 period | `ε ≥ 0` | `ε > 0`: with `ε = 0` no flow has positive length |
| Models 1 and 3 | No time bound on a flow | No time bound: the flow ends when the pilot's acceleration stops following the advisory, for example at the upper target of a two-sided advisory. That boundary depends on the state, so the models are triggered models and not time-triggered ones |
| Two-sided advisories, Models 3 to 5 | Any targets `vlo`, `vup` | Only consistent ones, `w·vlo ≤ w·vup` (`ConsistentAdvisory`). A pilot below both targets of an inconsistent advisory can follow neither, so the paper's runs end there |
| `alo ≤ aup`, Models 3 to 5 | Theorem 3 assumes it; the KYX artifact of Theorem 4 assumes only `aup > 0` | An argument of the models: below the lower target the pilot must accelerate by at least `alo` and at most `aup`. With `aup < alo` the paper's runs end there, so Theorem 4 holds there only because no run goes on |
| Models 4 and 5, loop | Eqs. (8) and (9): nested loops | One loop that keeps the advisory or selects one and resets the clock, as the KYX artifacts. The initial advisory may be kept |
| Claims | Safety | `Verified` for Models 1, 2, 3 and 5: safety, continuation of every run, and nontrivial pre- and postconditions. Model 4 is claimed safe only (`bounded_safe`): when a horizon ends, a new advisory must pass the model's test for a whole horizon and there need not be one, so a run can stop in time. Model 5 is `Verified` (`safeable_verified`) for a positive horizon and escape speeds with `reverse ≤ strengthen`; see the next two rows |
| Model 5, escape targets | Fixed vertical speeds `vloEx` (strengthening, same direction) and `vupEx` (reversal, opposite direction), shared by both directions (`dhfExtr`, `dhfUpExtr` in `AcasXSafeable.scala`) | Speeds relative to the advisory's direction (`EscapeSpeeds`, `SafeableWith`): a strengthening targets `w·strengthen`, a reversal `-w·reverse`. `Direct/` and the explicit formulations keep the KYX artifact's targets; their safety claims hold for all targets |
| Model 5, continuation | Safeability keeps a safe follow-up available at the end of the horizon (Section 5.3) | With the KYX artifact's targets, false whenever `vloEx ≠ vupEx`: for one direction the strengthening `{d, vloEx}` is weaker than the reversal `{d, vupEx}` of the other. Take `rp = 0`, `hp = 2`, `rv = 1`, `alo = aup = 1`, a horizon of `1` and `ε = min |vloEx - vupEx| 1`. If `vupEx < vloEx`, the encounter `(3, 3vupEx + 3 + ε, vupEx)` with `{up, vupEx + 1, vupEx + 1}` is safeable through the reversal `{down, vupEx}`. After one second of climbing at `a = 1`, the encounter `(2, 2vupEx + 5/2 + ε, vupEx + 1)` has no safeable advisory, so the run stops in time. The reversal is still safe there, but its own strengthening `{down, vloEx}` is too weak. If `vloEx < vupEx`, the mirrored run descends. `Extra/SafeableTimeLock.lean` proves the runs (`safeable_not_verified`). With relative speeds and `reverse ≤ strengthen` it holds: at the end of a horizon the escape is safe forever, and displayed as an advisory it is safeable, because its own strengthening flies at least as fast (`escapeAdvisory_safeable`). A horizon of `0` is excluded: then no run gains time at all |
| Reachability | Not stated | `CanReach` for every model (`Structured/Sanity/`): whenever a run's encounter passes the safety test for an advisory (and, in Model 2, a delay `δ` or `δ + ε`), the controller can display it |
| Safety tests | Not stated | `ControllerNeeded` for every model (`Structured/Sanity/`): with the test removed from the controller, a run from the region ends in an NMAC. Models 4 and 5 need a horizon longer than `0` |
