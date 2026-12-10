# Proving a case study

`Proof.lean` imports its `Model.lean` and `Lemmas.lean`, never `Challenge.lean`. It starts with
the spec predicates, copied from the challenge in the same order, then proves every claim of
`config.json` under the same name and with the same statement. Its module doc says which
argument each proof follows and where it departs from the paper's or the KYX artifact's proof.

Start every proof by finding the invariant: read the KYX artifact's proof if there is one (loop
invariants and differential cuts are written in it), and the proof of the nearest claim in the
reference case studies.

## Where a fact goes

- `Lemmas.lean`: a fact that mentions no model, about numbers, the track, real functions of
  time, the estimates of `Defs.lean`. Both proofs use it. Public, documented, grouped in a
  namespace per topic (`Braking`).
- `Proof.lean`, `private`: a fact about this formulation's model: what a decision can be, what
  a flow preserves, the invariant.
- `Extra/`: a result nobody asked for in `config.json`.

If the two proofs prove the same analytic step twice, the step belongs in `Lemmas.lean`, stated
for a function of time or for the ODE, not for a program.

## The three layers of a safety proof

Keep them apart; each has its own tools.

1. **Decisions.** Characterize what the controller returns, once, as a case split
   (`control_cases`, `decision_cases`):

   ```lean
   apply SetM.of_wp_run_mem hc
   unfold trainController
   vcgen (errorOnMissingSpec := false)
   all_goals simp_all
   ```

2. **Flows.** Show that each kind of flow keeps the invariant. The goal is an `Ensures`
   statement `pre [[evolve ode domain]] post`, proved with the differential rules of
   `CPSLib/Core/ODE.lean`:

   | Rule | Use |
   | --- | --- |
   | `dW` | the postcondition follows from the domain |
   | `dC (cut := …)` | prove a fact along the flow, then use it as part of the domain |
   | `dIeq`, `dIle`, `dIlt`, `dIge`, `dIgt` | a quantity keeps its sign because of its derivative |
   | `Ensures.nondet_choice` | both branches of a choice between two evolutions |

   A `dI` rule asks for the derivative of the quantity along the ODE. `ode_deriv` proves it,
   `ode_deriv [defs]` with extra unfolding; `autodiff` computes scalar Lie derivatives. For a
   quantified ODE supply the membership of every index used. The arithmetic left over is for
   `nlinarith`, `linarith`, `positivity`, with the needed sign facts stated by `have` first.

   When no differential invariant expresses the argument (a bound that depends on the distance
   travelled, a flow split at a time), reason about the trajectory itself: `Ensures.iff_run`
   and the evolution lemmas in `CPSLib/Stdlib/Helpers.lean`.

3. **The loop.** Compose decisions and flows into a claim about every run.

### The loop of a program (`Direct/`)

Two ways, both in use:

- *Intrinsic contracts* (FM11 `Direct/Proof.lean`, BouncingBall): restate the program as
  `prog'` with `requires`, `ensures` and an inline `invariant _pref _suff => …` before each
  loop's `do`; discharge what is left in `where finally | spec => …`; show `prog = prog'` by
  `rfl`; conclude with `(prog'.spec …).le_wp hpre res hrun`. Flow lemmas are registered with
  `@[spec]` so `vcgen` finds them. Needs
  `set_option experimental.vcgen true` and `set_option experimental.intrinsic true`.
- *One invariant lemma for a parameterized loop* (EMSOFT22 `trainProg_invariant`): when all
  models instantiate one loop, prove once that an invariant kept by a cycle is kept by the
  loop, and apply it per model:

  ```lean
  apply SetM.of_wp_run_mem hres
  unfold trainProg
  vcgen (errorOnMissingSpec := false) invariants
  | inv1 => fun _ _ train => inv train
  ```

`vcgen` generates all verification conditions in one go. Look at the goals it leaves before
writing the cases (their names and number depend on the program), and close them with
`all_goals …` or `case vcN => …`. Do not unfold `SetM`, its monad instance or `SetM.run`
globally; `SetM.of_wp_run_mem` and `simp only [SetM.wp_pure, binderNameHint]` are the bridge.

### The loop of a model (`Structured/`)

A model's loop is generic, so the proof fills in a structure
(`CPSLib/Stdlib/ModelFacts.lean` has one theorem per structure):

- `SimpleTimeTriggeredModel.Safety m inv`: every decision's flow stays in the invariant for a
  period (`Plant.StaysIn`). `Safety.ensures` gives the invariant on every run.
- `SimpleEventTriggeredModel.Safety m`: the event regions are the invariant.
- `TriggeredModel.Safety m inv`: any kind.

EMSOFT22 proves the structure once for all five controllers (`trainModel_safety`) from the
case split on decisions and one `StaysIn` lemma per kind of decision, then each `_safe` theorem
supplies the invariant and derives the postcondition from it.

A time-triggered model that takes the decisions of an event-triggered one can inherit its
safety through `SimpleTimeTriggeredModel.refines_event` (`ghcTimed_refines_ghcEvent` in FM11).

## `Verified`

Prove it field by field; no single lemma gives it.

```lean
theorem conservative_verified … :
    (conservative params track hT e).Verified (pre := …) (post := …) where
  safe := conservative_safe params track hT e hBounds
  timeLockFree := trainModel_timeLockFree params track hT _ e _ hBounds hGradual
  nontrivial := initial_and_beyond _ e
```

- `safe`: as above.
- `timeLockFree`: `timeLockFree_of_uniform` needs a uniform gain of time from every state of the
  plant's domain, and that every decision leaves the state in the domain. The gain comes from
  `gain_of_rank`: exhibit one run that either gains `δ` or lowers a rank (EMSOFT22: a moving
  train brakes until it stops, a stopped train holds for a period). Exhibiting a run means
  constructing a trajectory and using `mem_step_of_evolution`; the existence of a solution of a
  nonlinear ODE is a real proof obligation (Picard-Lindelöf in `braking_flow`) and may need an
  assumption that safety did not, such as Lipschitz track maps. Such an assumption appears in
  the claim and in `DEVIATIONS.md`.
- `nontrivial`: two configurations, one satisfying `pre`, one violating `post`.

If `timeLockFree` cannot be proved, the model has a time-lock or a decision whose flow cannot
start. Say so and show the state; do not weaken the claim to bare safety on your own.

## Sanity claims

`Sanity/Proof.lean` imports `Structured/Proof.lean` and reuses its flows, invariants and
controller lemmas. Lemmas that only the sanity claims use belong in `Sanity/Proof.lean`.

- `CanReach`: `CanReach.of_everywhere` when the condition alone gives a run to the goal;
  otherwise prove `reaches` for a configuration on a run, where `program_invariant` gives the
  plant's domain. The run is usually one step: the environment keeps its context
  (`environment_stays`), the controller takes the decision, and a flow of length `0` follows
  (`mem_step_of_evolution`). `occurs` needs one configuration that satisfies `pre` and the
  condition.
- `ControllerNeeded`: `relaxes` is a membership lemma for the two controllers. For
  `counterexample`, build the model with the relaxed controller
  (`{ m with controller := relaxed, controller_total := … }`), a start, and one run that leaves
  `post`, usually one step with an explicit flow (ACASX `immediate_testNeeded`).

## Working method

- Use the language server for goals and diagnostics, and try candidate tactics at a position
  before editing. Compile the whole file only at the end.
- Search before proving a general fact: `CPSLib/Stdlib/Helpers.lean`, the case study's
  `Lemmas.lean`, then Mathlib.
- After `unfold` a pattern-matching predicate is not reduced; `dsimp only [Pred]` reduces it.
  After introducing a result, `dsimp only` before the next `intro` if the goal starts with a
  `let`.
- Prefer `apply` to `refine` for the rules. If a rule does not apply, look at the goal first:
  the precondition, the domain or the postcondition usually has another shape than expected.
- When stuck on a verification condition, check the invariant before the tactics. An invariant
  that is too weak for the next phase fails at the phase boundary, not where it is wrong.
- Toolchain: `Set` is a structure (`{x | …}`, not a lambda); after a toolchain change, restart
  the language server before trusting it.

## Before reporting

- No `sorry` in the proof file and none of its imports.
- `scripts/check-examples.sh CPSLib/Examples/NAME` accepts every config.
- The statements in `Challenge.lean` are the ones that were agreed on.
- `DEVIATIONS.md` has a row for every assumption, misprint or false claim the proofs revealed.
- Report what was proved, what was not, and what Comparator said, in those words.
