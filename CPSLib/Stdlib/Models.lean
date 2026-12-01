import CPSLib.Core.ODE
import CPSLib.Tactic.EventRegion

/-!
# Hybrid models: definitions

In short:
- One `Plant` with a mode `K` (use `Unit` when there is none). Its `domain` is where the
  physics is valid. Assumptions about the environment during a flow that read the command
  belong in the flow of a `HybridModel` (`Plant.flowUnder`).
- A `Controller` is one decision program. It reads the mode, the previous command, the state
  and the time, so it can keep time through its command. The loop asks for a totality proof
  (`controller_total`), found by the tactic of the same name. An
  always-available fallback is written in the program itself, e.g. `brake <|> drive`.
- A `ControlLoop` holds the discrete half of a cycle: `environment`, `controller`, `reset`. A
  `HybridModel` adds a flow. Its hybrid program (`HybridModel.program`) is written once as an
  imperative `do` block, and every claim about models is defined once on it. A model whose
  flow is not an evolution of the plant in a closed domain is a `HybridModel` with its own flow.
- Model kinds fix the flow. A `ConstrainedModel ι` evolves the plant inside
  `constraint i k c s d ∧ plant.domain k s` for an index `i : ι` chosen in every cycle, where `d`
  is the time since the decision (`Plant.constrainedFlow`); every evolution domain must be closed,
  so no run misses its boundary, and `flow_eq` rejects any other flow. The kinds derive the
  constraint from their own fields and fix it by an `_eq` field:

  ```
  HybridModel
  └─ ConstrainedModel ι            constraint : ι → K → C → S → ℝ → Prop
     ├─ EventConstrainedModel ι    regions : ι → K → C → S → Prop, covering the domain
     │  └─ EventTriggeredModel     event, outside
     └─ TimeConstrainedModel       timeConstraint : K → C → ℝ → Prop
        └─ TimeTriggeredModel      period
  ```

  Event-constrained flows are bounded by the state, time-constrained ones by the time since the
  decision. Parameter facts are arguments of a model definition.
- Programs return a `Config` with named fields, including the total elapsed time. Each flow
  measures its own duration with a clock that starts at zero, and the cycle adds it to `time`.
- Safety arguments are structures with named obligations, each with one generic theorem:
  `ConstrainedModel.Safety` for every kind, and the specialised `TimeTriggeredModel.Safety`
  (flows of at most one period) and `EventTriggeredModel.Safety` (the event region as invariant,
  with an obligation only for flows that start on or beyond its boundary).
- `TimeTriggeredModel.refines_event` is one theorem for models with and without modes.
- Liveness is stated on runs: `HybridModel.HasProgress` (some cycle lets positive time pass,
  so no time-lock) and `HybridModel.Diverges` (runs reach every time, so no Zeno behaviour).
  Both are properties of one configuration; the lemmas require them at every configuration in
  the plant's domain, since outside it no flow can start.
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

/-! ## Building blocks -/

/-- Physics. `K` is discrete state that is fixed during a flow and owned by the environment
(modes, populations, disturbance inputs). `C` is the controller's command. -/
structure Plant (K S C D : Type) where
  dynamics : K → C → D
  /-- Where the physics is valid, e.g. `0 ≤ v`. -/
  domain : K → S → Prop := fun _ _ => True

/-- A hybrid configuration: environment mode, last command, continuous state, and the time
elapsed since the start of the run. -/
structure Config (K C S : Type) where
  mode : K
  command : C
  state : S
  time : ℝ

/-- A decision program: from the mode after the environment's move, the previous command, the
state and the time, the possible next commands. -/
abbrev Controller (K S C : Type) := K → C → S → ℝ → SetM C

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
  controller_total : ∀ k c s t, (SetM.run (controller k c s t)).Nonempty := by controller_total

/-! ## Hybrid models

What every model kind shares: a control loop and a flow of `plant`. A flow returns the end state
and the duration of the flow. Time- and event-triggered models are written as one of the kinds of
`ConstrainedModel`, which fix the flow. Any other model is written as a
`HybridModel` directly, with its own flow, e.g. one built with `Plant.flowUnder`. Its flow is then
part of the model that a reader has to check, as the evolution domain of a dL model is. -/

/-- A control loop together with the flow of one cycle. -/
structure HybridModel {K S C D : Type} (plant : Plant K S C D) extends ControlLoop K S C where
  flow : K → C → S → SetM (S × ℝ)

/-- A flow of the plant for any duration, in its domain and under a further constraint that may
read the command, e.g. pilot compliance with an advisory. A clock that starts at zero measures
its duration. -/
def Plant.flowUnder {K S C D : Type} [Evolvable D S] (plant : Plant K S C D)
    (constraint : K → C → S → Prop) (k : K) (c : C) (s : S) : SetM (S × ℝ) :=
  evolve (plant.dynamics k c, timeODE)
         (fun (s, _) => plant.domain k s ∧ constraint k c s)
         (s, 0)

namespace HybridModel

variable {K S C D : Type} {plant : Plant K S C D}

/-- The hybrid program. -/
def program (h : HybridModel plant) (x : Config K C S) : SetM (Config K C S) := do
  let mut (k, c, s, t) := (x.mode, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    k ← h.environment k s
    c ← h.controller k c s t
    s := h.reset k c s
    let (s', d) ← h.flow k c s
    s := s'
    t := t + d
  return ⟨k, c, s, t⟩

/-- One cycle: environment, decision, reset, flow. The program runs any number of them
(`program_eq`), and the theorems are proved one cycle at a time. -/
def step (h : HybridModel plant) (x : Config K C S) : SetM (Config K C S) := do
  let k ← h.environment x.mode x.state
  let c ← h.controller k x.command x.state x.time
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
    ∀ c ∈ SetM.run (h.controller k x.command x.state x.time),
      (SetM.run (h.flow k c (h.reset k c x.state))).Nonempty

/-- Progress at `x`: some cycle from `x` lets positive time pass. A time-lock is a configuration
where this fails. Outside the plant's domain no flow can start, so a model has no time-lock if
this holds at every `x` in the domain. -/
def HasProgress (h : HybridModel plant) (x : Config K C S) : Prop :=
  ∃ y ∈ SetM.run (h.step x), x.time < y.time

/-- Divergence at `x`: runs from `x` reach every time. Zeno behaviour (infinitely many cycles in
bounded time) is a failure of this. Like `HasProgress`, it is required at every `x` in the
plant's domain. -/
def Diverges (h : HybridModel plant) (x : Config K C S) : Prop :=
  ∀ T : ℝ, ∃ y ∈ SetM.run (h.program x), x.time + T ≤ y.time

/-- Zero cycles: the program can always stop at once, so `x` is reachable from itself. -/
theorem mem_program_self (h : HybridModel plant) (x : Config K C S) :
    x ∈ SetM.run (h.program x) := by
  simp only [program, mem_run_bind, mem_run_choose, true_and]
  refine ⟨0, ?_⟩
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp

/-- A verified safety claim about a model, which cannot hold vacuously. A safety claim speaks
only about the runs a model has. A decision whose flow cannot start ends its run without a
trace, a run that cannot get past some time says nothing about later times, and an empty `pre`
or a trivial `post` makes any claim true. `Verified` rules all of these out:
- `safe`: every run from `pre` stays in `post`.
- `ready`: every decision on such a run can be carried out.
- `diverges`: from every configuration such a run reaches, time can still get anywhere, so
  there are neither time-locks nor Zeno runs.
- `pre_satisfiable`: some configuration satisfies `pre`.
- `reachable`: from every configuration in `pre` some configuration is reachable. This always
  holds (zero cycles reach `x` itself), so it is filled in by default; `diverges` says much more.
- `post_falsifiable`: some configuration violates `post`, so `post` is not trivially true.

It fixes no proof method: each model kind proves it either from any proof of safety and
readiness together with `Diverges`, or from a safety argument. -/
structure Verified (h : HybridModel plant) (pre post : Config K C S → Prop) : Prop where
  safe : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), post y
  ready : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), h.Ready y
  diverges : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), h.Diverges y
  pre_satisfiable : ∃ x, pre x
  reachable : ∀ x, pre x → ∃ y, y ∈ SetM.run (h.program x) := fun x _ => ⟨x, h.mem_program_self x⟩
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
  relaxes : ∀ k c s t, SetM.run (h.controller k c s t) ⊆ SetM.run (unmonitored k c s t)
  counterexample : ∃ x, pre x ∧ ∃ y ∈ SetM.run (HybridModel.program ({ h with
    controller := unmonitored
    controller_total := fun k c s t => (h.controller_total k c s t).mono (relaxes k c s t) } :
      HybridModel plant) x), ¬ post y

end HybridModel

/-! ## Constrained models -/

/-- The flow of a constrained cycle in mode `k` under command `c`: some index `i` is chosen, and
the plant evolves inside `constraint i k c s d ∧ plant.domain k s`, where `d` is the time since
the decision, measured by a clock that starts at zero. -/
def Plant.constrainedFlow {K S C D ι : Type} [Evolvable D S] (plant : Plant K S C D)
    (constraint : ι → K → C → S → ℝ → Prop) (k : K) (c : C) (s : S) : SetM (S × ℝ) := do
  let i ← choose ι
  evolve (plant.dynamics k c, timeODE)
    (fun (s, d) => constraint i k c s d ∧ plant.domain k s) (s, 0)

/-- A model whose flow is an evolution of the plant inside a closed evolution domain: the domain
of the mode together with one of the constraints indexed by `ι`, which may read the mode, the
command, the state and the time since the decision. Because every evolution domain is closed, a
run reaches every boundary of it, so the next decision comes at the latest when the state leaves
it. By default closedness is proved for standard predicates, all at once or by cases on the index,
the mode or the command. -/
structure ConstrainedModel {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    (plant : Plant K S C D) (ι : Type) extends HybridModel plant where
  /-- The constraints on the flow. -/
  constraint : ι → K → C → S → ℝ → Prop
  /-- Every evolution domain, of the state and the time since the decision, is closed. -/
  closed : ∀ i k c, IsClosed {(s, t) : S × ℝ | constraint i k c s t ∧ plant.domain k s} := by
    first
      | (intro _ _ _; event_closed; done)
      | (intro i; cases i <;> (intro _ _; event_closed; done))
      | (intro _ k; cases k <;> (intro _; event_closed; done))
      | (intro _ _ c; cases c <;> (event_closed; done))
      -- again, so that a failure reports the plain goal
      | (intro _ _ _; event_closed)
  flow := plant.constrainedFlow constraint
  /-- The flow is the constrained one. -/
  flow_eq : flow = plant.constrainedFlow constraint := by rfl

namespace ConstrainedModel

variable {K S C D ι : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant K S C D}

/-- `m.StaysIn region k c s`: every flow from `s` in mode `k` under command `c`, inside any of its
evolution domains, stays in `region`. -/
def StaysIn (m : ConstrainedModel plant ι) (region : S → Prop) (k : K) (c : C) (s : S) : Prop :=
  ∀ i, Ensures (evolve (plant.dynamics k c, timeODE)
      (fun (s, d) => m.constraint i k c s d ∧ plant.domain k s))
    (fun (s', d) => s' = s ∧ d = 0) (fun (s', _) => region s')

/-- The safety argument of a constrained model, as two named obligations: every environment move
keeps the invariant, and every flow after a decision stays in it. -/
structure Safety (m : ConstrainedModel plant ι) (inv : K → C → S → Prop) : Prop where
  environment : ∀ k c s, inv k c s → ∀ k' ∈ SetM.run (m.environment k s), inv k' c s := by
    intro _ _ _ h _ h'; obtain rfl := Set.mem_singleton_iff.mp h'; exact h
  controller : ∀ k c s t, inv k c s → ∀ c' ∈ SetM.run (m.controller k c s t),
    m.StaysIn (inv k c') k c' (m.reset k c' s)

end ConstrainedModel

/-! ## Event-constrained models -/

/-- An event-constrained model: the flow is bounded by regions of the state, indexed by `ι`, which
may read the mode and the command. The next decision comes at the latest when the state leaves
the region it flows in. Where two regions meet only at their boundaries, leaving one is entering
the other, so the controller is called at every crossing. Together the regions cover the plant's
domain, for some command. -/
structure EventConstrainedModel {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    (plant : Plant K S C D) (ι : Type) extends ConstrainedModel plant ι where
  /-- The regions of each mode and command. -/
  regions : ι → K → C → S → Prop
  constraint i k c s _ := regions i k c s
  /-- The constraints are the regions. -/
  constraint_eq : constraint = fun i k c s _ => regions i k c s := by rfl
  /-- Every state of the plant's domain lies in some region, for some command: for the current
  one when the regions do not read the command. -/
  covers_whole : ∀ k (_ : C) s, plant.domain k s → ∃ i c', regions i k c' s

/-- An event-triggered model: two regions, the event region (`true`) and the region along and
beyond its boundary (`false`). The next decision comes at the latest when the state reaches the
boundary of the event region. In mode `k` the flow runs inside `event k ∧ plant.domain k` until
the event, and inside `outside k ∧ plant.domain k` along and beyond the event boundary. By
default `outside` is the closure of the complement of the event region, and the closedness and
coverage proofs are filled automatically for standard predicates. -/
structure EventTriggeredModel {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    (plant : Plant K S C D) extends EventConstrainedModel plant Bool where
  /-- The event region of each mode: the flow runs inside it until the event. -/
  event : K → S → Prop
  /-- Where the flow runs along and beyond the event boundary. By default the closure of the
  complement of the event region. -/
  outside : K → S → Prop := fun k s => s ∈ closure {s' | ¬ event k s'}
  regions b k _ s := if b then event k s else outside k s
  closed := by
    intro b
    cases b <;> (intro _ _; simp only [Bool.false_eq_true, ↓reduceIte]; event_closed; done)
  covers_whole := by apply CPSLib.EventRegionTactic.covers_event_outside; covers_whole
  /-- The regions are the event region and the region beyond it. -/
  regions_eq : regions = fun b k _ s => if b then event k s else outside k s := by rfl

namespace EventTriggeredModel

variable {K S C D : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant K S C D}

/-- `e.KeepsRegion k c s`: a flow that starts at `s` on or beyond the event boundary under
command `c` stays in the event region. It holds trivially when `s` is strictly inside. -/
def KeepsRegion (e : EventTriggeredModel plant) (k : K) (c : C) (s : S) : Prop :=
  Ensures (evolve (plant.dynamics k c)
      (fun s => e.outside k s ∧ plant.domain k s))
    (fun s' => s' = s) (e.event k)

/-- The safety argument of an event-triggered model, as two named obligations. -/
structure Safety (e : EventTriggeredModel plant) : Prop where
  environment : ∀ k s, e.event k s →
    ∀ k' ∈ SetM.run (e.environment k s), e.event k' s := by
    intro _ _ h _ h'; obtain rfl := Set.mem_singleton_iff.mp h'; exact h
  controller : ∀ k c s t, e.event k s →
    ∀ c' ∈ SetM.run (e.controller k c s t), e.KeepsRegion k c' (e.reset k c' s)

end EventTriggeredModel

/-! ## Time-constrained models -/

/-- A time-constrained model: the command bounds how long its flow may run. The time constraint
reads the mode, the command and the time since the decision, e.g. a bound recorded in the command
for the time an ODE may still run. -/
structure TimeConstrainedModel {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    (plant : Plant K S C D) extends ConstrainedModel plant Unit where
  /-- How long the flow may run after the decision. -/
  timeConstraint : K → C → ℝ → Prop
  constraint _ k c _ d := timeConstraint k c d
  /-- The constraint is the time constraint. -/
  constraint_eq : constraint = fun _ k c _ d => timeConstraint k c d := by rfl

/-- `plant.StaysIn region period k c s`: flowing from `s` under command `c` for at most
`period` never leaves `region`. -/
def Plant.StaysIn {K S C D : Type} [Evolvable D S] (plant : Plant K S C D)
    (region : S → Prop) (period : PosReal) (k : K) (c : C) (s : S) : Prop :=
  Ensures (evolve (plant.dynamics k c, timeODE)
      (fun (s, t) => t ≤ (period : ℝ) ∧ plant.domain k s))
    (fun (s', t) => s' = s ∧ t = 0) (fun (s', _) => region s')

/-- A time-triggered model: the next decision comes at the latest after `period`. -/
structure TimeTriggeredModel {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    (plant : Plant K S C D) extends TimeConstrainedModel plant where
  period : PosReal
  timeConstraint _ _ d := d ≤ (period : ℝ)
  /-- The time constraint is the period. -/
  timeConstraint_eq : timeConstraint = fun _ _ d => d ≤ (period : ℝ) := by rfl

namespace TimeTriggeredModel

variable {K S C D : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant K S C D}

/-- The safety argument of a time-triggered model, as two named obligations. -/
structure Safety (m : TimeTriggeredModel plant) (inv : K → C → S → Prop) : Prop where
  environment : ∀ k c s, inv k c s → ∀ k' ∈ SetM.run (m.environment k s), inv k' c s := by
    intro _ _ _ h _ h'; obtain rfl := Set.mem_singleton_iff.mp h'; exact h
  controller : ∀ k c s t, inv k c s → ∀ c' ∈ SetM.run (m.controller k c s t),
    plant.StaysIn (inv k c') m.period k c' (m.reset k c' s)

end TimeTriggeredModel

/-! ## Controller combinators

Each builds a `Controller`. Their totality theorems (`withFallback_total`, `monitored_total`,
`observing_total`, `forEach_total`) are in `CPSLib.Stdlib.ModelFacts`. -/

namespace Controller

variable {K S C : Type}

/-- A nominal controller next to a `fallback` that is always available, written
`nominal.withFallback fallback`. Totality follows from the fallback alone
(`withFallback_total`), so the nominal part can be changed without a new totality proof. -/
def withFallback (nominal fallback : Controller K S C) : Controller K S C := fun k c s t =>
  fallback k c s t <|> nominal k c s t

/-- Only the decisions of `nominal` that the guard permits, written `nominal.withGuard permits`.
Dropping the guard only adds decisions (`withGuard_subset`). -/
def withGuard (nominal : Controller K S C) (permits : K → S → C → Prop) : Controller K S C :=
  fun k c s t => do
    let a ← nominal k c s t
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
    Controller K S C := fun k c s t => do
  let o ← sense k s
  ctrl k c o t

/-- A population: every active agent decides for itself from the same state, and inactive
agents keep their command. -/
noncomputable def forEach {I A : Type} (active : K → Set I) (agent : I → Controller K S A) :
    Controller K S (I → A) := fun k c s t => chooseFrom {a |
  (∀ i ∈ active k, a i ∈ SetM.run (agent i k (c i) s t)) ∧
    ∀ i, i ∉ active k → a i = c i}

end Controller

end CPSLib
