# Modelling a case study

Read with `CPSLib/Examples/EMSOFT22/` open. The names below are from it.

## `Defs.lean`

What both formulations use, and nothing about the control loop:

- parameter structures with one doc line per field (`Parameters`, `Track`),
- the dynamics as plain functions (`acceleration`),
- what a controller computes (`stopDistConservative`, `brakeDistAir`),
- the assumptions on constants and environment as named predicates (`Bounds`, `GradualTrack`,
  `TrackBounds`), not as conjunctions repeated in every claim,
- instantiations (`Freight.parameters`).

Its module doc introduces the case study for a reader who has not read the paper: what the
system is, what can go wrong, what the controller decides, and how the file is organised.

## `Direct/Model.lean`: the paper's programs

Transcribe each model of the paper as a program in `SetM`. The table gives the usual
translation from a dL hybrid program:

| dL | Lean |
| --- | --- |
| `x := e` | `let mut` and assignment, or `{ s with x := e }` on a state structure |
| `x := *` | `let x ← choose ℝ` |
| `x := *; ?P(x)` | `choose`, then `unless P x do abort`; `chooseFrom {x \| P x}` if `P` is not decidable |
| `?P` | `unless P do abort`, or `ensure P` if `P` is not decidable |
| `α ∪ β` | `let b ← choose Bool; if b then … else …`, or `<\|>` between two programs |
| `α*` | `let n ← choose ℕ; for _ in [:n] do …` |
| `{x' = f(x) & Q}` | `evolve ode domain state` |

- The state of a program with several variables is a structure with named fields (`Train`),
  documented field by field. The coordinates that evolve are bundled into a tuple only at the
  evolution (`MotionState`, `motionODE`, `motionDomain`, `dynamics`).
- An ODE and a domain are functions defined by pattern matching on that tuple, with unused
  coordinates named `_x`.
- A guard predicate is `@[reducible]` so `unless` finds its `Decidable` instance.
- Where the paper's models share a loop, write the loop once with a parameter (`trainProg` takes
  the stopping distance and the dynamics) and instantiate it per model with named arguments,
  one per line.
- Each definition's doc comment cites the paper (`see Section IV-A, Model 1`) and the KYX artifact
  file, and says what a failed test rejects.
- In a loop that translates simultaneous control of several agents, read every choice from the
  state before the loop and collect the results separately. A shadowed variable must not leave
  a later phase reading an old value.

## `Structured/Model.lean`: the system as a hybrid model

`CPSLib/Stdlib/Models.lean` is the reference: it holds only definitions, and its module doc
explains every notion. Read it first. In short, a model is filled in, not programmed:

| Part | Meaning | EMSOFT22 |
| --- | --- | --- |
| context `K` | what the environment changes between cycles; `Unit` if nothing | `Unit` |
| state `S` | what evolves | `TrainState` |
| command `C` | what the controller decides and the flow keeps fixed | `Decision` |
| `Plant` | `dynamics` per context and command, and the `domain` where the physics is valid | `trainPlant` |
| controller | one decision program, a plain function of the state components | `trainController` |
| `reset` | what a decision changes in the state | `release` |
| model kind | how long a flow may run | `SimpleTimeTriggeredModel`, `period` |

Choosing the kind:

- `SimpleTimeTriggeredModel`: the next decision comes at the latest after `period`.
- `SimpleEventTriggeredModel E`: flows are bounded by regions of the state, one pair per event
  (`ghcEvent` in `CPSLib/Examples/FM11/Structured/Model.lean`).
- `TriggeredModel` directly: constraints that read the command or mix events and time.
- `HybridModel` with its own flow: anything that is not an evolution of the plant in a closed
  domain.

Conventions:

- The controller is one `do` block that takes the state components as arguments. The model
  wraps it once: `controller _ _ := fun (p, v, _) _ => trainController params stopDist e p v`.
  Do not compose it from helper programs or combinators that hide the decision.
- The command is an inductive type with one constructor per kind of decision when the decisions
  differ in kind (`drive al`, `brake`, `hold`).
- The clock of the paper's program is not part of the state: the model keeps the time since
  the decision.
- The fields a model must prove (`controller_total`, `environment_stays`, closedness of event
  regions) have default tactics. When one fails, prove the fact before the model and pass it
  (`llcController_total` in FM11).
- End the file with `#show_hp model`, which prints the model's hybrid program, and compare the
  output with the paper's program.
- The module doc lists what plays the role of `K`, `S`, `C`, and every difference from
  `Direct/Model.lean` with its reason.

A model must be able to run. A state from which the only decision has no flow of positive
length (EMSOFT22's braking at `v = 0`) makes `Verified` unprovable, and rightly so. The repair is
a modelling decision (the `.hold` decision), recorded in `DEVIATIONS.md`, not a weaker claim.

## `Challenge.lean`: the claims

The spec predicates come first, each defined by pattern matching on the whole state:

```lean
/-- The train is strictly before the end of its movement authority `e`. -/
def WithinAuthority (e : ℝ) : TrainState → Prop
  | (p, _, _) => 0 < e - p
```

A claim about a program quantifies over its runs:

```lean
theorem conservative_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      Bounds params track → Initial (brakeDistConservative params) e train →
        ∀ res ∈ SetM.run (conservativeProg params track e train),
          WithinAuthority e res := sorry
```

A claim about a model is `Verified`:

```lean
theorem conservative_verified (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : Bounds params track) (hGradual : GradualTrack params track) :
    (conservative params track hT e).Verified
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (post := fun x => WithinAuthority e x.state) := sorry
```

- One claim per theorem of the paper, named after what it says (`slope_safe`,
  `taylor_verified`), with a doc comment that cites the theorem and the KYX artifact file.
- Read the precondition as a set of states and ask whether it is empty, and the postcondition
  whether it is trivial. `Verified.nontrivial` asks for both in a structured claim; in a direct
  claim nothing does.
- Safety at the end of a run and safety throughout a flow are different claims. A test after an
  evolution constrains only the accepted endpoints.
- If a claim needs an assumption the paper does not state, the claim says so in its doc
  comment and `DEVIATIONS.md` gets a row.
- Add every claim's full name to `config.json`.

## `Structured/Sanity/Challenge.lean`: sanity claims

`Verified` does not notice a guarded decision that can never be taken: a run that never takes
it neither stops nor breaks safety. Nor does it notice a test that never matters. Two kinds of
claims check the structured model for this:

- `CanReach pre condition goal`, one per guarded decision: whenever on a run from `pre` the
  situation `condition` arises, in which the guard passes, some run goes on to `goal`, the
  decision taken; and `condition` arises on some run.
- `ControllerNeeded pre post relaxed`, one per test: with `relaxed`, the model's controller
  without the test, some run from `pre` leaves `post`. Name the relaxed controller: the default,
  any command, is the weakest claim.

```lean
theorem conservative_canReach_drive (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : Bounds params track) (hGradual : GradualTrack params track) (al : ℝ)
    (hal : -params.bmax ≤ al ∧ al < params.amax) :
    (conservative params track hT e).CanReach
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (condition := fun x => Fits (fun _ v => stopDistConservative params v) e x.state)
      (goal := fun x => x.command = .drive al) := sorry

theorem conservative_testNeeded (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : TrackBounds params track) :
    (conservative params track hT e).ControllerNeeded
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (post := fun x => WithinAuthority e x.state)
      (relaxed := uncheckedController params) := sorry
```

- `pre` and `post` are those of the model's `Verified` claim (or of its safety claim).
- The condition is the guard as a predicate on the state (`Fits`), and the goal is the decision
  (`x.command = .drive al`). Which decisions should be possible, and when, is the claim's
  choice: the model cannot know which of its decisions are meant to be taken.
- A claim makes the assumptions of the model's `Verified` claim. If it needs more, its doc
  comment says why (EMSOFT22: `TrackBounds`, so that a train at rest can start).
- The relaxed controller is the model's controller with the test removed and nothing else
  changed, defined in `Sanity/Challenge.lean` after the predicates.
- Add the claims' full names to `Sanity/config.json`.
