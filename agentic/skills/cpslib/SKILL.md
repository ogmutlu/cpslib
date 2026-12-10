---
name: cpslib
description: Formalize a cyber-physical systems case study in CPSLib and prove it. Covers the case-study layout (Defs, Lemmas, Direct, Structured, Structured/Sanity, Extra, DEVIATIONS.md), writing models and claims, proving them, and checking the result with Lean Comparator. Use when adding, restructuring, modelling or proving anything under CPSLib/Examples. Not for general Lean or Mathlib work.
---

# CPSLib case studies

A case study formalizes one paper: its hybrid programs, its theorems, and proofs of them.
The code is the reference for the API. This skill says where things go, in which order to
work, and which rules the code cannot state.

Reference case studies, in this order:

- `CPSLib/Examples/EMSOFT22/`: the full layout, with `DEVIATIONS.md` and a time-triggered model.
- `CPSLib/Examples/FM11/`: quantified dynamics, intrinsic contracts, an event-triggered model
  and a refinement between two models.
- `CPSLib/Examples/FM09/`: triggered models whose evolution domain depends on the command, the
  environment as pilots, a command that is the phase of a maneuver (FTRM), and `CanReach`
  claims for a `Verified` model and for one that is only safe.

Read the files of one of them before writing a new file of the same kind. Older case studies
(the small examples) keep `Model.lean`, `Challenge.lean` and `Proof.lean`
directly in their folder. Leave their layout alone unless asked to restructure them.

## Layout

```text
CPSLib/Examples/NAME/
  Defs.lean          what both formulations share: types, dynamics, estimates, assumptions
  Lemmas.lean        facts about Defs.lean that both proofs use; no model is mentioned
  DEVIATIONS.md      every difference from the paper and its KYX artifact
  Direct/            the paper's models, transcribed as programs
    Model.lean
    Challenge.lean
    Proof.lean
    config.json
  Structured/        the same system as a hybrid model of CPSLib.Stdlib.Models
    Model.lean
    Challenge.lean
    Proof.lean
    config.json
    Sanity/          claims that the structured model is not vacuous
      Challenge.lean
      Proof.lean
      config.json
  Extra/             anything else: derivations, ablations, equivalences, counterexamples
```

| File | Holds | Imports | Namespace |
| --- | --- | --- | --- |
| `Defs.lean` | Definitions and the case study's introduction | Core | `NAME` |
| `Lemmas.lean` | Theorems about numbers, functions and the definitions | `Defs` | `NAME` |
| `*/Model.lean` | Programs or models. No claim, no `sorry` | `Defs` | `NAME.Direct`, `NAME.Structured` |
| `*/Challenge.lean` | The spec predicates and the claims, each `:= sorry` | its `Model` | same as its model |
| `*/Proof.lean` | The same predicates and claims, proved | its `Model`, `Lemmas` | same as its model |
| `Structured/Sanity/Challenge.lean` | `CanReach` and `ControllerNeeded` claims, their predicates and relaxed controllers, each claim `:= sorry` | `Structured/Challenge` | `NAME.Structured` |
| `Structured/Sanity/Proof.lean` | The same, proved, with the lemmas only they use | `Structured/Proof` | `NAME.Structured` |
| `Extra/*.lean` | Results outside the claims | whatever it needs | `NAME.Topic` |

Rules that follow from how Comparator judges:

- `Proof.lean` never imports `Challenge.lean`. It repeats the spec predicates and the theorem
  statements word for word, under the same namespace and names.
- `Sanity/Challenge.lean` imports `Structured/Challenge.lean` and uses its spec predicates.
  `Sanity/Proof.lean` imports `Structured/Proof.lean`, which repeats them, and repeats only the
  predicates and relaxed controllers that `Sanity/Challenge.lean` adds.
- Everything a claim mentions, other than the spec predicates and the relaxed controllers of
  `ControllerNeeded` claims, is defined once, in `Model.lean` or `Defs.lean`, so both files
  refer to the same constants. A program written out in both files can be rejected even when
  the text is the same (see Checking).
- `config.json` lists the challenge module, the proof module (as `solution_module`), the full
  names of the claims, and the permitted axioms `propext`, `Quot.sound`, `Classical.choice`.

`Direct` and `Structured` are two formulations of one system. `Direct` stays as close to the
paper as Lean allows, so a reader can compare it line by line. `Structured` may claim more:
a `Verified` claim also says that runs continue, and `Structured/Sanity/` claims that the model
is not vacuous: its guarded decisions can be taken (`CanReach`) and its tests are needed
(`ControllerNeeded`). Each difference between the two is written in
the header of `Structured/Model.lean` and in `DEVIATIONS.md`. What both formulations use goes
to `Defs.lean`, controllers and dynamics included (FM11: `l_ctrl`, `f_ctrl`, `dyn`). A theorem
that relates a structured model to a direct program goes to `Extra/`
(`FM11/Extra/llcEquivalence.lean`).

A new case study is registered in `CPSLib.lean` (its `Proof` modules, `Sanity.Proof` included).
If it should appear on the literate site, its `Defs`, `Model` and `Challenge` modules
(`Sanity.Challenge` included) are also added as roots of `CPSLibCaseStudies` in `lakefile.toml`,
which is the site's list of pages. `literate.toml` gives each page its title and display options,
and `CPSLib/CaseStudies.lean`, the site's overview page, lists the case study with its paper.

## Order of work

1. Read the paper and its KYX artifact. Where they differ, decide which one Lean follows and start
   `DEVIATIONS.md` with that row. The default is the KYX artifact, since it is what was proved.
2. `Defs.lean`: types, dynamics, the controller's estimates, the assumptions on constants.
3. `Direct/Model.lean`, then `Direct/Challenge.lean`. See [modelling.md](modelling.md).
4. `Structured/Model.lean`, then `Structured/Challenge.lean`, then
   `Structured/Sanity/Challenge.lean`: a `CanReach` claim per guarded decision and a
   `ControllerNeeded` claim per test. See [modelling.md](modelling.md).
5. Have the user read the models and the claims before proving. A claim that is proved and then
   found to be wrong costs more than the review.
6. `Proof.lean` for each formulation, moving what both need into `Lemmas.lean`.
   See [proving.md](proving.md).
7. Check with Comparator (below), and update `DEVIATIONS.md` with what the proofs revealed:
   an assumption that turned out to be needed, a misprint, a claim that is false as printed.

## Rules for models and claims

- A program is one imperative `do` block: `let mut`, `for _ in [:n]`, `if`, `evolve`. One click
  on a definition must show the whole program.
- No `.1` or `.2` on a state in a model, a spec predicate or a claim. Define a predicate over
  the whole state by pattern matching (`def Safe … : State → Prop | (x, v) => …`) and apply it
  to the state. Inside proofs projections are tolerated.
- A test is `if …` or `unless P do abort` when `P` is decidable. `ensure P` is for conditions
  that cannot be decided, such as a quantifier over a population.
- A generic program or model is instantiated with named arguments, one per line.
- Parameter facts such as `0 < T` are arguments of the model definition, so the model exists
  only for parameters that make sense.
- `noncomputable section` is fine wherever Lean asks for it.

## Rules for the text

Doc comments and `DEVIATIONS.md` are part of the result: they are rendered on the literate site.

- Do not write "we", "our" or "let us". Name the actor: the controller, the paper, the
  KYX artifact, this file, the proof.
- Every model and claim cites what it transcribes: the section, model, equation or theorem of
  the paper, and the KYX artifact file if there is one.
- Write plainly enough that the user does not have to ask what a sentence means.
- `DEVIATIONS.md` is tables with the columns Item, Paper, KYX artifact, Lean, grouped into models
  and statements, with a last table for `Structured/`. A row says what Lean does and why.

## Rules for honesty

- Never add a guard, an assumption or a stronger domain to make a proof succeed without
  recording it in `DEVIATIONS.md`. If a claim is false as printed, prove the counterexample in
  `Extra/` and state the repaired claim.
- `SetM` is demonic and safety is about the runs that exist. An aborted branch has no result,
  so a test or a domain can make a safety claim vacuous. Safety and continuation are separate
  claims; do not offer one in place of the other.
- A structured claim is `Verified`, not bare safety, unless the user decides otherwise.
- Do not change a claim in `Challenge.lean` to fit a proof. If the statement has to change,
  say so, and change both files.
- No `sorry`, `admit`, new axiom or `unsafe` in a proof file.
- "Comparator accepts it" is only reported after Comparator ran and accepted it. A successful
  build, or statements that look the same, is a weaker result and is reported as such.

## Checking

While editing, use the Lean language server (the lean-lsp MCP tools where available:
diagnostics, goals, trying tactics at a position) and not a compile of the whole file per
attempt. After changing a model or `Defs.lean`, rebuild it before trusting the diagnostics of
a file that imports it: a stale `.olean` gives stale errors.

When a proof file has no errors:

```sh
lake build CPSLib.Examples.NAME.Direct.Proof CPSLib.Examples.NAME.Structured.Proof \
  CPSLib.Examples.NAME.Structured.Sanity.Proof
scripts/check-examples.sh CPSLib/Examples/NAME
```

`scripts/check-examples.sh` runs `lake comparator` on every `config.json` under the given
directory, or under `CPSLib/Examples` without an argument. Comparator accepts a config when
every named theorem of the proof states what the challenge states, uses only the permitted
axioms, and passes the kernel. It needs `bwrap`. Files in `Extra/` are not judged by it; build
them with `lake build` on their module.

If Comparator reports `Const does not match`, the challenge and the proof each define the
named constant, and the two definitions are different terms. The same source text is not
enough: the two files have different imports and earlier definitions, so Lean may pick another
type class instance or another auxiliary matcher. (`BouncingBall.prog` was such a case until it got a `Model.lean`: the
proof's extra import changed the `NormedSpace ℝ ℝ` instance inside `evolve`.) Move the
definition to `Model.lean` or `Defs.lean`. For the spec predicates, which have to be in both
files, keep them first in `Proof.lean`, in the order of `Challenge.lean`, and built only from
constants of the model. The same holds for the predicates and relaxed controllers of
`Sanity/Proof.lean`. (IJRR17's `Structured/Proof.lean` once defined its spec predicates after
an invariant with the same pattern match, so `Initial` reused the invariant's matcher.)
