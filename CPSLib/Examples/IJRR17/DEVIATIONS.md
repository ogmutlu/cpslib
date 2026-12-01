# IJRR17: differences from the paper

The Lean models (`Model.lean`) and statements (`Challenge.lean`) transcribe Mitsch, Ghorbal,
Vogelbacher and Platzer, *Formal verification of obstacle avoidance and navigation of ground
robots*, IJRR 2017. The authors' KeYmaera X archive `robix.kyx`
(`keymaera/IJRR17/keYmaeraX/`) holds the proved versions of Theorems 1–9, 11 and 12. Where the
printed equations and the archive differ, Lean follows the archive, unless noted otherwise
below. Model 12 (Theorem 10) is not in the archive: the paper proved it in the older KeYmaera.

Equation numbers refer to the journal article.

## Notation

- Distances, headings and velocity bounds in the statements use the Euclidean norm, as the
  paper does: `0 < ‖pos - posObs‖`, `‖dir‖ = 1`, `‖vObs‖ ≤ Vobs`. The archive writes the same
  conditions with squares, e.g. `(x-xo)^2 + (y-yo)^2 > 0`. `Proof.lean` proves the squared
  forms and translates.
- `infNorm` is the paper's `‖·‖∞`, used in all clearance guards.
- Visibility in Model 6 is a `Bool`. The paper and the archive use a real number that is
  positive when the obstacle is visible.

## Models

| Model | Paper | Archive | Lean |
|---|---|---|---|
| 2 (static) | Obstacle not in the ODE | Same | Obstacle moves with velocity zero, so it stays put |
| 3, 6 (dynamics) | (24) and (40) write the robot's speed equation as `v_r' = a`, while `p_r' = s d` and the domain `s ≥ 0` use `s` | One speed variable `v` | One speed variable `speed`. The printed `v_r` is a misprint for `s` |
| 5 (refined obstacle) | Phase length and speed test use the obstacle's reaction time `τ` (33)–(34). Any acceleration within the speed bound | Robot cycle time `ε` for both, and `-bObs ≤ aObs` | As the archive. `τ` still enters through `friendlyMargin` |
| 6 (orientation) | Instantiates Model 1's controller (37): steering bounded by `Ω`, braking keeps `ω` | No steering bound; `ω` set from `ω·r = s` after every choice, braking included | As the paper. `ω·r = s` holds when a curve is chosen and is kept by `ω' = a/r` |
| 9 (actuator) | `0 < Δa` is part of the test (49) | `0 < Δa ≤ 1` is a parameter assumption | As the paper; the theorem assumes `0 < Δa ≤ 1` as the archive does |
| 10 (velocity) | Controller receives `ŝ`; guard (53) uses `ŝ + Δs` | Same | The sensor returns `ŝ + Δs` and the guard is Model 3's. Same condition |
| 12 (many obstacles) | Sort `O` of obstacles; guard (57) prints `-s²/a`; dynamics (58) print `d' = -ω d⊥` | Not in the archive | Natural-number identities, of which the set `obsIds` is tracked: only those move, change velocity and are tested. `-s²/(2a)` as in (44), and `d' = ω d⊥` as in every other model. Both printed forms are misprints |
| 13 (waypoint) | Last branch tests the chain `-b ≤ a ≤ (Vg - s)/ε ≤ A` (67), which also requires `(Vg - s)/ε ≤ A` | `a ≤ (Vg - s)/ε` and `a ≤ A` separately | As the archive |
| 14 (intersection) | Intersection at any point `(xr, xo)`; the fallback is "Model 3 for one dimension" | Intersection at `0` on both paths; fallback: brake, stay stopped, or accelerate fully if the robot can still stop before `0` | As the archive, so the paper's `xr - p` reads `-pos` |

## Statements

| Theorem | Paper | Archive | Lean |
|---|---|---|---|
| 1, 2, 5–9: initial state | (15): stopped, apart, `r ≠ 0`, unit heading | No `r ≠ 0` (every new curve tests it) | As the archive (`Initial`) |
| 2, 3, 5–9: postcondition | `s ≠ 0 → …` | `0 < s → …` | As the archive. The two agree because speed stays nonnegative |
| 3: initial state | (36): clearance `η_obs`, `r ≠ 0`, unit heading | Stopped robot, clearance `η_obs` in the infinity norm (a stronger requirement), `‖vObs‖ ≤ V`, unit heading, no radius condition | As the archive (`FriendlyInitial`) |
| 3: obstacle can stop | (35) with Model 5 as printed | Model 5 as in the archive; the claim does not require the robot to be stopped | As the archive (`PassiveFriendlySafe`) |
| 7: parameters | `Δa > 0` | `0 < Δa ≤ 1` | As the archive |
| 8: parameters | `Δv ≥ 0`, although Model 10 names the speed error `Δs` | `DV ≥ 0` | `0 ≤ Δs`, named as in Model 10. The theorem's `Δv` is a naming slip for the same bound |
| 10: initial state | (59): stopped, `r ≠ 0`, unit heading | Not in the archive | Adds `‖vObs i‖ ≤ Vobs i` for tracked obstacles. Without it the printed theorem is false: `Extra/Counterexample.lean` |
| 11: parameters | (69): `0 < Vg` and `Vg·ε + Vg²/(2b) < 2Δg` | `2Aε ≤ Vg` and `Vg·ε + Vg²/(2b) < Δg` | As the archive (`WaypointBounds`) |
| 12: intersection | At `(xr, xo)` | At `0` on both paths | As the archive |
