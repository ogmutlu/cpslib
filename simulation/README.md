# ACASX aircraft encounter playback

A Python/Plotly viewer managed with [uv](https://docs.astral.sh/uv/guides/projects/).
It produces one standalone HTML file that opens offline. Select a Lean-generated
encounter and watch two aircraft approach, respond to advisories, and pass. A time
slider, numeric time input, play/pause/reset, and playback speed control the animation.
No Python server or live Lean process is needed during playback.
The viewer source lives in `viewer.js`. The Python exporter bundles it, Plotly,
and the trace data into the standalone HTML output.

From the repository root:

```sh
lake build CPSLib.Examples.ACASX.Extra.Simulation.Immediate.Main \
  CPSLib.Examples.ACASX.Extra.Simulation.Safeable.Main
lake env lean --run CPSLib/Examples/ACASX/Extra/Simulation/Immediate/Main.lean \
  --output simulation/output/traces
lake env lean --run CPSLib/Examples/ACASX/Extra/Simulation/Safeable/Main.lean \
  --output simulation/output/traces
uv run --project simulation python simulation/viewer.py simulation/output/traces \
  --output simulation/output/acasx.html --open
```

The first `uv run` installs the locked dependencies. Omit `--open` to generate the
file without opening a browser. Pass one `*.segments.json` file to view just that
execution, or multiple files/directories to compare scenarios using the dropdown.
Generated traces and HTML live in the ignored `output/` directory.

The main view is an aircraft side view with optional flight paths. Both aircraft
carry translucent cylindrical pucks,
with half-extents `rp/2` horizontally and `hp/2` vertically. Their side-view
extents overlap exactly at the NMAC threshold; oval caps suggest depth.
Configuration values and the current advisory are shown alongside the playback controls. The intruder holds its altitude. To realize the
model's relative horizontal motion, both aircraft move at half the closing speed
in opposite directions. This is a display convention; the model specifies no
individual horizontal speeds. Axes and aircraft symbols are not to scale.

The expandable **Flight diagrams** section retains the relative encounter path,
NMAC rectangle, altitude difference, velocity/target, acceleration, and separation
margin. Plotly's toolbar supports zooming, panning, and image export. Exact rational
segment choices and Lean theorem names are available in separate expandable sections.

## Lean results

The six Model 1 encounters are:

- **Late recovery with reversals**, and its descending mirror: initially moving
  toward the intruder's altitude, followed by changing responses and advisories.
- **Close converging recovery**, and its descending mirror: the aircraft already
  overlap horizontally and initially approach the vertical boundary before recovering.
- **Maneuvering collision without initial safety**: seven compliant acceleration
  phases end at `r = h = 0`; initial safe-region membership is omitted. The generic
  exporter detects its colliding endpoint using exact rational arithmetic.
- **Collision without parameter bounds:** the same vertical maneuvers start at
  `r = -8` with `rv = -1`. Initial `LexplQ` is true, but `BoundsQ` is false. Q
  reaches `r = h = 0` at `t = 8`. This is a Q-only bounds ablation, with no claim
  that the execution refines R or the original HP.

Under `BoundsQ p`, successful Q executions are covered by the supplied-choice
refinement chain. The exporter records the bounds check and allows Q-only
ablations outside those bounds; it includes a refinement theorem reference only
when `BoundsQ` holds. It records exact diagnostic results, without
per-trajectory certificates or additional result-theorem names:

- **Safety assumptions satisfied:** both `BoundsQ` and initial `LexplQ` pass,
  and the final endpoint is outside NMAC. Together with refinement, the original
  `immediate_safe` theorem establishes continuous safety.
- **Collision with missing assumptions:** `BoundsQ`, initial `LexplQ`, or both
  fail, and the exact final endpoint is in NMAC. The viewer identifies which checks
  failed. This is not a counterexample to the theorem with its assumptions.
- **Unexpected safety violation:** `BoundsQ` and initial `LexplQ` pass but the exact final
  endpoint is in NMAC. The viewer preserves and prominently flags this result for
  investigation; it does not assume the case away.
- **Execution only:** at least one initial safety assumption fails and the final
  endpoint is outside NMAC;
  safety is unclassified.

Both collision labels include a **Go to collision witness** button.

Endpoint collision detection is not an exhaustive search for interior collisions.
No classification is inferred from a sampled chart. The general refinement proofs
use only `propext`, `Classical.choice`, and `Quot.sound`.

### Model 5 Safeable

Model 5 includes recovery and reselection, its descending mirror, a close pass
with empty advisory rounds, and **Dive then climb**. In the last encounter the
ownship initially accelerates downward toward the intruder. Two successive
advisories arrest the dive, reaching zero vertical velocity at elapsed time
`3` with `r = 1/4` and `h = -107/100`. The vertical gap is then just
`7/100` beyond the NMAC threshold, while the aircraft overlap horizontally.
The ownship climbs away and selects a downward advisory after the horizontal
pass.

For a successful Model 5 export with `BoundsQ`, Lean's
`progQ_refines_original` places its final encounter, advisory, and clock in the
original hybrid program's result set. When the initial SafeableQ check and
clock bound also pass, the viewer shows **Final endpoint proved safe**. The
`accepted_endpoint_safe` theorem uses `ACASX.safeable_safe` to establish the
exact rational endpoint result. The Model 5 region shading uses exported
expressions on a floating-point mesh.

## Continuous motion

`CPSLib/Examples/ACASX/Extra/Simulation/Immediate/Main.lean` exports successful `immediateResponseProgQ`
results as `acasx-model1-segments-v2` JSON. Rationals are strings, such as `"3/20"`.
Each file includes:

- `name`, `parameters` (`rp`, `hp`, `rv`, `alo`), `initial`, `initial_advisory`,
  and `initial_lo_safe`;
- `segments`, in execution order, with `start_time`, `duration`, `initial`, `after`,
  `acceleration`, the active `advisory`, a `replaced` flag, `polynomials`, and `lo_safe`.
- `verification`, with `outcome` (`safe`, `counterexample`, `safety_violation`, or
  `execution`), Booleans `bounds_satisfied`, `initial_lexpl`, and
  `initial_safe_region` (their conjunction), `execution_theorem` (null when bounds
  fail), and `witness_time` (or null). Both collision outcomes require a witness time.

Advisories use `direction: "up" | "down"` and a rational `target`. States use `r`,
`h`, and `v`. A replacement takes effect **before** its segment starts. The initial
advisory remains separately recorded, including for empty executions.

Lean exports ascending coefficient lists for each coordinate, in local segment time.
For example, `["-2", "0", "-1/2"]` denotes `-2 - t²/2`. Both Python and the browser
use a generic Horner evaluator for any finite degree, including constants and zero.
They contain no ACASX integration routine or hardcoded coordinate evolution equations.
Python checks the polynomials at both boundaries with exact rational arithmetic;
the browser evaluates them using floats for arbitrary slider times.

At a shared boundary, the next segment's choice is displayed; zero-duration choices
are retained, and the last choice is shown at the final endpoint. The curve mesh
is finite. These v2 fields are required; old v1 exports must be regenerated in Lean.

## Dynamic LoSafe region

Lean's `Main.lean` exports a parameterized expression tree for the six-case
`LexplQ` formula, with parameters and advisory substituted. Each segment carries
its active advisory's expression; `initial_lo_safe` supports empty executions.
The remaining variables are `r`, `h`, and `v`. When bounds fail, this is labeled
as a Lexpl-only plot; its equivalence to LoSafe is not claimed. Division follows
Lean field semantics: dividing by zero evaluates to zero.

The browser uses a generic interpreter for arithmetic, comparisons, and Boolean
operations. The LoSafe panel shades a finite mesh in `(r,h)` at the current
polynomial velocity. Moving the slider changes the region continuously with
velocity; advisory replacement switches expressions at its iteration boundary.
Green means the exported predicate holds, beige means it does not; the red box is
NMAC around the ownship at `(0,0)`. The blue dot is the intruder at relative
position `(r,h)`; the gray path shows its full relative trajectory. Thus green
marks allowed intruder positions for the current velocity and advisory, under the
model assumptions. Both aircraft are explicitly labeled in this relative frame.
A state outside LoSafe is not thereby proved unsafe.

Expression nodes are arrays: `["const", "3/2"]`, `["var", "v"]`, or
`[operator, left, right]`. Arithmetic supports `add`, `sub`, `mul`, `div`, `min`,
`max`; predicates support `lt`, `le`, `and`, `or`, `implies`, and `["true"]`.
Python validates the grammar and converts rational constants for display. The
browser interprets only this fixed grammar, without evaluating generated code.

**The visualization export correspondence is unproved.** The existing program
refinement proofs remain unchanged. Coefficient and region-expression generation,
serialization, finite-mesh shading, and float rendering are outside those proofs.

The exporter preserves the actual HP iteration boundaries. Schedules are supplied
explicitly in Lean; segment durations are maneuver choices rather than integration
step sizes. Python contains no selectable scenario definitions.

## Checks and proof boundary

Python parses rational strings with `fractions.Fraction` and checks exact time/state
continuity, advisory bookkeeping, and agreement of every exported endpoint with the
exported polynomials before rendering. These checks detect malformed exports; they do
not reprove the replacement guards or establish that arbitrary JSON follows the HP.
Result metadata is supplied by Lean and is not a proof certificate or an
authentication mechanism. Imported files without metadata receive no safety label.
Python additionally checks that a reported collision witness agrees with the exact
final state and duration.

The main execution guarantee is `progQ_refines_original` in
`CPSLib/Examples/ACASX/Extra/Simulation/Immediate/Refinement.lean`. It assumes `BoundsQ p`
and composes Q-to-R and R-to-original-HP refinement with the same supplied choice list. Shorter lists or
a shorter final duration express stopped executions directly. There is no separate
progress or trace-observation interface. Under those bounds, the real-program
proof establishes compliance over the entire evolution interval. Bounds-omitting exports carry no R/HP guarantee.
The renderer requires nonnegative horizontal and positive vertical puck dimensions;
it allows negative closing speed and nonpositive acceleration bounds for ablations.
JSON serialization and the Python/JavaScript renderer, including its floating-point
reconstruction, are not formally verified. Execution soundness alone
does not imply collision avoidance: the ablation trace deliberately enters the
NMAC region. Positive displayed margin means `abs r > rp` or `abs h > hp` at that
time; zero is on the unsafe boundary. Scenario units are illustrative model units.

Run the reconstruction and input-validation regressions with:

```sh
uv run --project simulation --locked pyright --project simulation
uv run --project simulation --locked ruff check simulation
uv run --project simulation --locked ruff format --check simulation
uv run --project simulation --locked python -m unittest discover -s simulation -v
```

The project includes Pyright and Ruff as development dependencies. Pyright checks
both Python files in strict mode using `simulation/.venv`. JSON inputs are validated
before they enter the typed state/segment model. Plotly's untyped API is isolated
behind the small `Figure` and `GraphObjects` interfaces in `viewer.py`.
