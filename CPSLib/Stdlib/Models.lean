import CPSLib.Core.ODE
import CPSLib.Tactic.EventRegion

/-!
# Hybrid models: definitions

Models are defined by filling in structures, and they denote `SetM` programs.
`meetings/triggered-design.md` explains the choices.

In short:
- One `Plant` with a mode `K` (use `Unit` when there is none). Its `domain` is where the
  physics is valid. Assumptions about the environment during a flow that read the command
  belong in the flow of a `HybridModel` (`Plant.flowUnder`).
- A `Controller` is one decision program. It may read the previous command. The loop asks for a
  totality proof (`controller_total`), found by the tactic of the same name. An
  always-available fallback is written in the program itself, e.g. `brake <|> drive`.
- A `ControlLoop` holds the discrete half of a cycle: `environment`, `controller`, `reset`. A
  `HybridModel` adds a flow. Its hybrid program (`HybridModel.program`) is written once as an
  imperative `do` block, and every claim about models is defined once on it. A model whose
  flow is neither periodic nor event-triggered is a `HybridModel` with its own flow.
- `TimedModel` and `EventModel` extend `HybridModel` with a period or with event regions. Each
  fixes its flow by a default (`Plant.periodicFlow`, `Plant.eventFlow`), and `flow_eq` rejects
  any other flow. `SwitchedModel` (in `CPSLib.Stdlib.Switched`) does the same for a region per
  mode. Parameter facts are arguments of a model definition.
- Programs return a `Config` with named fields, including the total elapsed time. Each flow
  measures its own duration with a clock that starts at zero, and the cycle adds it to `time`.
- Safety arguments are structures with named obligations (`TimedModel.Safety`,
  `EventModel.Safety`), each with one generic theorem.
- `TimedModel.refines_event` is one theorem for models with and without modes.
- Liveness is stated on runs and on the plant's domain: `HybridModel.HasProgress` (some cycle
  lets positive time pass, so no time-lock) and `HybridModel.Diverges` (runs reach every time,
  so no Zeno behaviour).
- `Verified` bundles a safety claim with what keeps it from being vacuous: every decision on a
  run can be carried out (`HybridModel.Ready`), time diverges from every reachable
  configuration, the precondition is satisfiable, and the postcondition is falsifiable. Each
  model kind has two ways to prove it: safety and readiness by any method together with
  `Diverges` (`verified_of_diverges`), or a safety argument (`Safety.verified`).
- Two checks from Selvaraj et al.: `ControlLoop.environment_stays` (the environment can always
  leave the mode as it is, so it cannot be forced to help an exploiting controller) and
  `HybridModel.MonitorNeeded` (removing the monitor, i.e. allowing more decisions, makes the
  model unsafe).
- Controller combinators: `Controller.withFallback` (an always-available decision next to a
  nominal controller), `Controller.withGuard` (only the decisions a guard permits),
  `Controller.observing` (sensing), `Controller.forEach` (one agent per member of a population)
  and `Controller.monitored` (an untrusted controller behind a monitor).

This file holds only definitions, so that it can be read as the reference of the language: it
contains everything a claim about a model mentions. The theorems about these definitions are in
`CPSLib.Stdlib.ModelFacts`, which imports this file. Models import that one.

`#show_hp m` (in `CPSLib.Tactic.ShowHP`) prints the hybrid program of a model as imperative code.

Worked examples: `CPSLib/Examples/FM11/Extra/llcEventTime.lean` and `ghcEventTime.lean`.
-/

noncomputable section

namespace CPSLib

/-- Strictly positive real numbers, used for time-triggered maximum reaction delays. -/
abbrev PosReal := { ε : ℝ // 0 < ε }

/-- The topological closure of the states where `eventRegion` fails. -/
abbrev closedComplement {S : Type} [TopologicalSpace S] (eventRegion : S → Prop) : S → Prop :=
  fun st => st ∈ closure {s | ¬ eventRegion s}

/-- Flow regions on the two sides of an event trigger.
`eventRegion` must be closed, and `outsideRegion` must cover `closedComplement eventRegion`
so continuous trajectories can always resume across the event boundary after a control update.
Both proofs are filled automatically for standard predicates via `event_closed` and
`event_outside_covers`. -/
structure EventRegions (S : Type) [TopologicalSpace S] where
  eventRegion : S → Prop
  closed_event : IsClosed {s | eventRegion s} := by event_closed
  outsideRegion : S → Prop := closedComplement eventRegion
  outside_covers : ∀ st, closedComplement eventRegion st → outsideRegion st := by
    event_outside_covers

/-! ## Building blocks -/

/-- Physics. `K` is discrete state that is fixed during a flow and owned by the environment
(modes, populations, disturbance inputs). `C` is the controller's command. -/
structure Plant (K S C D : Type) where
  dynamics : K → C → D
  /-- Where the physics is valid, e.g. `0 ≤ v`. -/
  domain : K → S → Prop := fun _ _ => True

/-- A decision program: from the mode, the previous command and the state, the possible next
commands. -/
abbrev Controller (K S C : Type) := K → C → S → SetM C

/-- A hybrid configuration: environment mode, last command, continuous state, and the time
elapsed since the start of the run. -/
structure Config (K C S : Type) where
  mode : K
  command : C
  state : S
  time : ℝ

/-- The discrete half of a control cycle. -/
structure ControlLoop (K S C : Type) where
  /-- Discrete environment moves before the decision (population changes, disturbances). -/
  environment : K → S → SetM K := fun k _ => pure k
  controller : Controller K S C
  /-- Deterministic jump of the continuous state after the decision (clock resets, bounces). -/
  reset : K → C → S → S := fun _ _ s => s
  /-- The environment can always leave the mode as it is. A test in `environment` that reads the
  plant state can therefore never force the environment to help the controller (the exploiting
  controller of Selvaraj et al.). -/
  environment_stays : ∀ k s, k ∈ SetM.run (environment k s) := by
    intro _ _; exact Set.mem_singleton _
  /-- The controller always has an answer. -/
  controller_total : ∀ k c s, (SetM.run (controller k c s)).Nonempty := by controller_total

/-! ## Hybrid models

What every model kind shares: a control loop and a flow of `plant`. A flow returns the end state
and the duration of the flow. Time- and event-triggered models are written as a `TimedModel` or
an `EventModel`, which fix the flow. Any other model is written as a `HybridModel` directly,
with its own flow, e.g. one built with `Plant.flowUnder`. Its flow is then part of the model
that a reader has to check, as the evolution domain of a dL model is. -/

/-- A control loop together with the flow of one cycle. -/
structure HybridModel {K S C D : Type} (plant : Plant K S C D) extends ControlLoop K S C where
  flow : K → C → S → SetM (S × ℝ)

/-- A flow of the plant for any duration, in its domain and under a further constraint that may
read the command, e.g. pilot compliance with an advisory. A clock that starts at zero measures
its duration. -/
def Plant.flowUnder {K S C D : Type} [Evolvable D S] (plant : Plant K S C D)
    (constraint : K → C → S → Prop) (k : K) (c : C) (s : S) : SetM (S × ℝ) :=
  evolve (plant.dynamics k c, timeODE)
    (fun (s, _) => plant.domain k s ∧ constraint k c s) (s, 0)

namespace HybridModel

variable {K S C D : Type} {plant : Plant K S C D}

/-- The hybrid program. -/
def program (h : HybridModel plant) (x : Config K C S) : SetM (Config K C S) := do
  let mut (k, c, s, t) := (x.mode, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    k ← h.environment k s
    c ← h.controller k c s
    s := h.reset k c s
    let (s', d) ← h.flow k c s
    s := s'
    t := t + d
  return ⟨k, c, s, t⟩

/-- One cycle: environment, decision, reset, flow. The program runs any number of them
(`program_eq`), and the theorems are proved one cycle at a time. -/
def step (h : HybridModel plant) (x : Config K C S) : SetM (Config K C S) := do
  let k ← h.environment x.mode x.state
  let c ← h.controller k x.command x.state
  let (s, d) ← h.flow k c (h.reset k c x.state)
  return ⟨k, c, s, x.time + d⟩

/-- Any finite number of cycles: the program, one `step` at a time. -/
def iterate (h : HybridModel plant) (x : Config K C S) : SetM (Config K C S) := do
  let mut x := x
  for _ in [:(← choose ℕ)] do
    x ← h.step x
  return x

/-- From `x`, every environment move and every decision can start its flow. -/
def Ready (h : HybridModel plant) (x : Config K C S) : Prop :=
  ∀ k ∈ SetM.run (h.environment x.mode x.state),
    ∀ c ∈ SetM.run (h.controller k x.command x.state),
      (SetM.run (h.flow k c (h.reset k c x.state))).Nonempty

/-- Progress at `x`: if `x` is in the plant's domain, some cycle lets positive time pass. A
time-lock is a configuration where this fails; a model has none if it holds for every `x`. -/
def HasProgress (h : HybridModel plant) (x : Config K C S) : Prop :=
  plant.domain x.mode x.state → ∃ y ∈ SetM.run (h.step x), x.time < y.time

/-- Divergence at `x`: if `x` is in the plant's domain, runs from `x` reach every time. Zeno
behaviour (infinitely many cycles in bounded time) is a failure of this. -/
def Diverges (h : HybridModel plant) (x : Config K C S) : Prop :=
  plant.domain x.mode x.state → ∀ T : ℝ, ∃ y ∈ SetM.run (h.program x), x.time + T ≤ y.time

/-- A verified safety claim about a model, which cannot hold vacuously. A safety claim speaks
only about the runs a model has. A decision whose flow cannot start ends its run without a
trace, a run that cannot get past some time says nothing about later times, and an empty `pre`
or a trivial `post` makes any claim true. `Verified` rules all of these out:
- `safe`: every run from `pre` stays in `post`.
- `ready`: every decision on such a run can be carried out.
- `diverges`: from every configuration such a run reaches, time can still get anywhere, so
  there are neither time-locks nor Zeno runs.
- `pre_satisfiable`: some configuration satisfies `pre`.
- `post_falsifiable`: some configuration violates `post`, so `post` is not trivially true.

It fixes no proof method: each model kind proves it either from any proof of safety and
readiness together with `Diverges`, or from a safety argument. -/
structure Verified (h : HybridModel plant) (pre post : Config K C S → Prop) : Prop where
  safe : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), post y
  ready : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), h.Ready y
  diverges : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x),
    ∀ T : ℝ, ∃ z ∈ SetM.run (h.program y), y.time + T ≤ z.time
  pre_satisfiable : ∃ x, pre x
  post_falsifiable : ∃ x, ¬ post x

/-- The monitor is needed for safety (the challenged controller of Selvaraj et al.). Without
this, a safety claim may rest on what is assumed of an untrusted controller instead of on the
monitor.
- `relaxes`: `unmonitored`, the controller without its monitor, only adds decisions. Its totality
  follows from the model's.
- `counterexample`: with `unmonitored`, some run from `pre` leaves `post`.

Together with safety of the model, the violation needs a decision the monitor forbids, so it
cannot come from the plant alone (`MonitorNeeded.forbidden_decision`). -/
structure MonitorNeeded (h : HybridModel plant) (unmonitored : Controller K S C)
    (pre post : Config K C S → Prop) : Prop where
  relaxes : ∀ k c s, SetM.run (h.controller k c s) ⊆ SetM.run (unmonitored k c s)
  counterexample : ∃ x, pre x ∧ ∃ y ∈ SetM.run (HybridModel.program ({ h with
    controller := unmonitored
    controller_total := fun k c s => (h.controller_total k c s).mono (relaxes k c s) } :
      HybridModel plant) x), ¬ post y

end HybridModel

/-! ## Time-triggered models -/

/-- The flow of a time-triggered cycle: at most `period`, measured by a clock that starts at
zero. -/
def Plant.periodicFlow {K S C D : Type} [Evolvable D S] (plant : Plant K S C D)
    (period : PosReal) (k : K) (c : C) (s : S) : SetM (S × ℝ) :=
  evolve (plant.dynamics k c, timeODE)
    (fun (s, d) => d ≤ (period : ℝ) ∧ plant.domain k s) (s, 0)

/-- `plant.StaysIn region period k c s`: flowing from `s` under command `c` for at most
`period` never leaves `region`. -/
def Plant.StaysIn {K S C D : Type} [Evolvable D S] (plant : Plant K S C D)
    (region : S → Prop) (period : PosReal) (k : K) (c : C) (s : S) : Prop :=
  Ensures (evolve (plant.dynamics k c, timeODE)
      (fun (s, t) => t ≤ (period : ℝ) ∧ plant.domain k s))
    (fun (s', t) => s' = s ∧ t = 0) (fun (s', _) => region s')

/-- A time-triggered model: the next decision comes at the latest after `period`. -/
structure TimedModel {K S C D : Type} [Evolvable D S] (plant : Plant K S C D)
    extends HybridModel plant where
  period : PosReal
  flow := plant.periodicFlow period
  /-- The flow is the periodic one. -/
  flow_eq : flow = plant.periodicFlow period := by rfl

namespace TimedModel

variable {K S C D : Type} [Evolvable D S] {plant : Plant K S C D}

/-- The safety argument of a time-triggered model, as two named obligations. -/
structure Safety (m : TimedModel plant) (inv : K → C → S → Prop) : Prop where
  environment : ∀ k c s, inv k c s → ∀ k' ∈ SetM.run (m.environment k s), inv k' c s := by
    intro _ _ _ h _ h'; obtain rfl := Set.mem_singleton_iff.mp h'; exact h
  controller : ∀ k c s, inv k c s → ∀ c' ∈ SetM.run (m.controller k c s),
    plant.StaysIn (inv k c') m.period k c' (m.reset k c' s)

end TimedModel

/-! ## Event-triggered models -/

/-- The flow of an event-triggered cycle: inside the event region, or along and beyond its
boundary. A clock that starts at zero measures its duration. -/
def Plant.eventFlow {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    (plant : Plant K S C D) (regions : K → EventRegions S) (k : K) (c : C) (s : S) :
    SetM (S × ℝ) :=
  evolve (plant.dynamics k c, timeODE)
    (fun (s, _) => (regions k).eventRegion s ∧ plant.domain k s) (s, 0)
  <|>
  evolve (plant.dynamics k c, timeODE)
    (fun (s, _) => (regions k).outsideRegion s ∧ plant.domain k s) (s, 0)

/-- An event-triggered model: the next decision comes at the latest when the state reaches
the boundary of the event region. -/
structure EventModel {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    (plant : Plant K S C D) extends HybridModel plant where
  regions : K → EventRegions S
  flow := plant.eventFlow regions
  /-- The flow is the event-triggered one. -/
  flow_eq : flow = plant.eventFlow regions := by rfl

namespace EventModel

variable {K S C D : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant K S C D}

/-- `e.KeepsRegion k c s`: a flow that starts at `s` on or beyond the event boundary under
command `c` stays in the event region. It holds trivially when `s` is strictly inside. -/
def KeepsRegion (e : EventModel plant) (k : K) (c : C) (s : S) : Prop :=
  Ensures (evolve (plant.dynamics k c)
      (fun s => (e.regions k).outsideRegion s ∧ plant.domain k s))
    (fun s' => s' = s) (e.regions k).eventRegion

/-- The safety argument of an event-triggered model, as two named obligations. -/
structure Safety (e : EventModel plant) : Prop where
  environment : ∀ k s, (e.regions k).eventRegion s →
    ∀ k' ∈ SetM.run (e.environment k s), (e.regions k').eventRegion s := by
    intro _ _ h _ h'; obtain rfl := Set.mem_singleton_iff.mp h'; exact h
  controller : ∀ k c s, (e.regions k).eventRegion s →
    ∀ c' ∈ SetM.run (e.controller k c s), e.KeepsRegion k c' (e.reset k c' s)

end EventModel

/-! ## Controller combinators

Each builds a `Controller`. Their totality theorems (`withFallback_total`, `monitored_total`,
`observing_total`, `forEach_total`) are in `CPSLib.Stdlib.ModelFacts`. -/

namespace Controller

variable {K S C : Type}

/-- A nominal controller next to a `fallback` that is always available, written
`nominal.withFallback fallback`. Totality follows from the fallback alone
(`withFallback_total`), so the nominal part can be changed without a new totality proof. -/
def withFallback (nominal fallback : Controller K S C) : Controller K S C := fun k c s =>
  fallback k c s <|> nominal k c s

/-- Only the decisions of `nominal` that the guard permits, written `nominal.withGuard permits`.
Dropping the guard only adds decisions (`withGuard_subset`). -/
def withGuard (nominal : Controller K S C) (permits : K → S → C → Prop) : Controller K S C :=
  fun k c s => do
    let a ← nominal k c s
    ensure (permits k s a)
    return a

/-- An untrusted controller behind a monitor. `proposals` is the untrusted controller, written
with whatever is assumed of it. A proposal is passed on only if the monitor `permits` it, and
`fallback` is always available. `proposals.withFallback fallback` is the same controller
without its monitor, for `HybridModel.MonitorNeeded` (`monitored_subset`). -/
def monitored (fallback proposals : Controller K S C) (permits : K → S → C → Prop) :
    Controller K S C :=
  (proposals.withGuard permits).withFallback fallback

/-- Sensing: the controller sees the plant only through a measurement. -/
def observing {O : Type} (sense : K → S → SetM O) (ctrl : Controller K O C) :
    Controller K S C := fun k c s => do
  let o ← sense k s
  ctrl k c o

/-- A population: every active agent decides for itself from the same state, and inactive
agents keep their command. -/
noncomputable def forEach {I A : Type} (active : K → Set I) (agent : I → Controller K S A) :
    Controller K S (I → A) := fun k c s => chooseFrom {a |
  (∀ i ∈ active k, a i ∈ SetM.run (agent i k (c i) s)) ∧
    ∀ i, i ∉ active k → a i = c i}

end Controller

end CPSLib
