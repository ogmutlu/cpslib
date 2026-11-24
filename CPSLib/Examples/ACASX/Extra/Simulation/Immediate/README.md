# ACASX Model 1: supplied-choice simulation

Start with `immediateResponseProgQ` in **`Progs.lean`**: one executable rational
program in `do`/`for` notation. Each choice supplies an optional advisory replacement,
acceleration, and executed duration. The program checks the guards, computes exact
constant-acceleration endpoints, and returns the segments, or `none` on rejection.

The same file contains `immediateResponseProgR`, a matching real program with the
same choice list. `rationalExecution` embeds the successful Q result into real
states so the programs' outcome sets can be compared using `⊆` and `=`.

## Main specification

Read these theorems in **`Refinement.lean`**:

```text
progQ_refines_real:
  assuming BoundsQ p, executable Q program embedded into real states
    refines the R program with the same supplied choices

progR_refines_original:
  R program with supplied choices
    refines the original nondeterministic real HP

progQ_refines_original:
  their composition under BoundsQ p: every successful Q result is an HP outcome
```

The Q refinement theorems take `(bounds : BoundsQ p)` as an explicit assumption.
The R-to-HP theorem needs no bounds assumption.

The theorem is quantified over all choice lists. To stop after fewer iterations,
supply a shorter list. To stop during a flight, shorten the last choice's duration.
An empty list executes zero iterations; a zero-duration choice still performs its
advisory decision and guard checks. No separate progress or observation interface
is needed. Refinement requires each Q execution to match an HP execution; it does
not require Q to generate every real HP execution or irrational duration.

## Guards and dynamics

`lexpl_iff_loSafeFor` identifies the executable replacement guard with the original
implicit safe region under the explicit theorem assumption `BoundsQ p`. Q does not
check parameter bounds. They require `rp >= 0`, `hp > 0`, `rv >= 0`, and `alo > 0`. Keeping the
current advisory adds no safety guard that the original HP lacks.

Q checks compliance at the two flight endpoints. Velocity is affine and acceleration
constant, so `accepted_compliance` proves compliance throughout the real interval.
`exactStep_cast` identifies the rational update with the real polynomial solution.
The R-to-HP proof supplies that solution as an `IsEvolution` witness for the original
ODE and evolution domain. The loop proof uses `vcgen` to preserve HP reachability.

Refinement alone does not establish collision avoidance: the original
`immediate_safe` theorem also requires initial safe-region membership. The collision
scenario omits that assumption and does not refute the original safety theorem.

## Files

| File | Role |
| --- | --- |
| `Progs.lean` | Q/R programs and the rational-to-real result embedding. |
| `Definitions.lean` | Rational state, parameters, choices, guards, and endpoint equations. |
| `Refinement.lean` | Q → R → original HP proofs and their supporting lemmas. |
| `Main.lean` | Maneuver scenarios, trajectory coefficients, LoSafe expressions, and JSON export (unproved export correspondence). |

## Run and inspect

From the repository root:

```sh
lake build CPSLib.Examples.ACASX.Extra.Simulation.Immediate.Main
lake env lean --run CPSLib/Examples/ACASX/Extra/Simulation/Immediate/Main.lean \
  --output /tmp/acasx-model1-traces
uv run --project simulation python simulation/viewer.py /tmp/acasx-model1-traces \
  --output simulation/output/acasx.html --open
```

The scenarios contain fractional durations, changing accelerations, advisory
replacements, and reversals. Four start with both initial safety assumptions.
One collides without initial Lexpl; another collides with Lexpl but without BoundsQ
(`rv = -1`). The exporter records both checks and uses their conjunction for its
safety diagnostic. Outside BoundsQ it exports Q-only results with no refinement
theorem reference or R/HP claim. The viewer reconstructs motion between
exported boundaries using Lean-exported coefficient lists and generic Horner evaluation.
Lean also exports parameterized LoSafe expressions in `(r,h,v)`; the viewer draws
the region at the current velocity and advisory using a generic expression interpreter.
No export correspondence proofs were added.
JSON serialization and the Python/JavaScript renderer are outside the formal
program-refinement guarantee. Metadata is a diagnostic label and theorem reference,
not an embedded proof. The classifier distinguishes collisions without initial
safety assumptions from unexpected collisions with both assumptions (`safety_violation`),
recording `BoundsQ` and initial `LexplQ` explicitly in both cases. It never assumes
the latter case away. Endpoint collision detection does not search segment interiors.

Inspect proof dependencies with:

```lean
import CPSLib.Examples.ACASX.Extra.Simulation.Immediate.Refinement

#print axioms ACASX.Extra.Immediate.Simulation.progQ_refines_real
#print axioms ACASX.Extra.Immediate.Simulation.progR_refines_original
#print axioms ACASX.Extra.Immediate.Simulation.progQ_refines_original
```

Expected dependencies are only `propext`, `Classical.choice`, and `Quot.sound`.
Comparator acceptance is a separate check and is not claimed here.
