import CPSLib.Core.ODE
import CPSLib.Tactic.ModelObligations
import CPSLib.Tactic.HideDefaultArgs
import CPSLib.Tactic.ShowHPTemplate

/-!
# Hybrid models: definitions

- One `Plant` with a context `K` (`Unit` by default, for none). Its `domain` is where the
  physics is valid. Assumptions about the environment during a flow that read the command
  belong in the flow of a `HybridModel` (`Plant.flowUnder`).
- A `Controller` is one decision program. It reads the context, the previous command, the state
  and the time, so it can keep time through its command. The loop asks for a totality proof
  (`controller_total`), found by the tactic of the same name. An
  always-available fallback is written in the program itself, e.g. `brake <|> drive`.
  The tactics that find the obligations of a model are in `CPSLib.Tactic.ModelObligations`.
- A `ControlLoop` holds the discrete half of a cycle: `environment`, `controller`, `reset`, and
  `interrupt`, the environment's moves during a flow (none by default). A `HybridModel` adds a
  flow, one segment at a time: after an interrupt the flow goes on under the same command, from
  the time since the decision where it stopped. Its hybrid program (`HybridModel.program`) is
  written once as an imperative `do` block, with the interrupts as an inner loop, and every claim
  about models is defined once on it. A model whose flow is not an evolution of the plant in a
  closed domain is a `HybridModel` with its own flow.
- Model kinds fix the flow. A `TriggeredModel ι` evolves the plant inside
  `constraints i k c s τ ∧ plant.domain k s` for an index `i : ι` chosen in every cycle, where `τ`
  is the time since the decision (`Plant.triggeredFlow`); every evolution domain must be closed,
  so no run misses its boundary, and `flow_eq` rejects any other flow. The kinds derive the
  constraints from their own fields and fix them by an `_eq` field. An event-triggered model has
  no interrupts (`interrupt_eq`), so its controller is asked at every event:

  ```
  HybridModel
  └─ TriggeredModel ι                   constraints : ι → K → C → S → ℝ → Prop
     ├─ EventTriggeredModel Region      regions : (e : E) → Region e → K → S → Prop
     │  └─ SimpleEventTriggeredModel E  events, beyond: two regions per event
     └─ TimeTriggeredModel              timeConstraint : K → C → ℝ → Prop
        └─ SimpleTimeTriggeredModel     period
  ```

  Event-triggered flows are bounded by the state, time-triggered ones by the time since the
  decision. An event-triggered model has a family of events `E` (`Unit` for a single event), each
  with its own regions; a flow stays in one region of every event (`ι = (e : E) → Region e`), so
  a model states the regions of each event and never their combinations. Constraints that read
  the command, such as the region of the active ODE of a switched system, or that mix events and
  time, are written as a `TriggeredModel` directly. Parameter facts are arguments of a model
  definition.
- Programs return a `Config` with named fields, including the total elapsed time. The flow of a
  cycle measures the time since the decision with a clock that starts at zero and runs on over
  its interrupts, and the cycle adds it to `time`.
- Safety arguments are structures with named obligations, each with one generic theorem:
  `TriggeredModel.Safety` for every kind, and the specialised `SimpleTimeTriggeredModel.Safety`
  (flows of at most one period) and `SimpleEventTriggeredModel.Safety` (the event regions as
  invariant, with one obligation per event, only for flows that start on or beyond its boundary).
- `SimpleTimeTriggeredModel.refines_event` is one theorem for models with and without a context.
- Liveness is stated on runs: `HybridModel.Diverges` (runs reach every time, so neither a
  time-lock nor Zeno behaviour stops them). It is a property of one configuration; the lemmas
  require it at every configuration in the plant's domain, since outside it no flow can start.
- `Verified` bundles a safety claim with what keeps it from being vacuous: whatever is decided on
  a run, the run can go on past every time (`HybridModel.TimeLockFree`), and the claim is not
  trivial: some configuration satisfies the precondition and some violates the postcondition.
  On the configurations a run reaches, `TimeLockFree` is exactly that every decision can be
  carried out (`HybridModel.Ready`) and that time diverges (`timeLockFree_iff`). A model proves
  `Verified` field by field: `safe` by any method, typically a safety argument; `timeLockFree` from
  readiness and a uniform gain of time (`timeLockFree_of_uniform`); `nontrivial` by two
  configurations.
- Two checks from Selvaraj et al.: `ControlLoop.environment_stays` (the environment can always
  leave the context as it is, so it cannot be forced to help an exploiting controller; found by
  the tactic of the same name, which follows a run of the environment that changes nothing) and
  `HybridModel.ControllerNeeded` (relaxing the controller, by default to any command, makes the
  model unsafe).
- `HybridModel.CanReach`: whenever a situation arises on a run, the run can go on to a goal, e.g.
  a guarded decision is taken. `Verified` does not see a decision that can never be taken: a test
  that never passes removes runs, and fewer runs are still safe and may still continue.
- Controller combinators: `Controller.withFallback` (an always-available decision next to a
  nominal controller), `Controller.withGuard` (only the decisions a guard permits),
  `Controller.observing` (sensing), `Controller.forEach` (one agent per member of a population)
  and `Controller.monitored` (an untrusted controller behind a monitor).

This file holds only definitions, so that it can be read as the reference of the language: it
contains everything a claim about a model mentions. The theorems about these definitions are in
`CPSLib.Stdlib.ModelFacts`, which imports this file. Models import that one.

`#show_hp m` (in `CPSLib.Tactic.ShowHP`) prints the hybrid program of a model as imperative code,
with the values of the model's and the plant's fields written out; `#show_hp (detail := .fields) m`
keeps the fields by name.

Worked examples: `CPSLib/Examples/FM11/Structured/` and `CPSLib/Examples/EMSOFT22/Structured/`,
and `CPSLib/Examples/FM11/Extra/llcEventTime.lean`.
-/

noncomputable section

namespace CPSLib

/-- Strictly positive real numbers, used for time-triggered maximum reaction delays. -/
abbrev PosReal := { ε : ℝ // 0 < ε }

/-! ## Building blocks -/

/-- Physics. `S` is the continuous state and `C` the controller's command. `K` is discrete state
that is fixed during a flow and owned by the environment (modes, populations, disturbance inputs).
Most plants have no such context, so `K` is `Unit` by default.

`D` is the kind of dynamics a command selects. By default it is an ODE `S → S` on the state.
Only dynamics that need more name it. A QODE also says which indices move, `Set I × (S → S)` -/
structure Plant (S C : Type) (K : Type := Unit) (D : Type := S → S) where
  dynamics : K → C → D
  /-- Where the physics is valid, e.g. `0 ≤ v`. -/
  domain : K → S → Prop := fun _ _ => True

/-- A hybrid configuration: the context set by the environment, the last command, the continuous
state, and the time elapsed since the start of the run. -/
structure Config (K C S : Type) where
  context : K
  command : C
  state : S
  time : ℝ

/-- A decision program: from the context after the environment's move, the previous command, the
state and the time, the possible next commands. -/
abbrev Controller (K S C : Type) := K → C → S → ℝ → SetM C

/-- The discrete half of a control cycle. -/
structure ControlLoop (K S C : Type) where
  /-- Discrete environment moves before the decision (population changes, disturbances). -/
  environment : K → S → SetM K := fun k _ => pure k
  controller : Controller K S C
  /-- Deterministic jump of the continuous state after the decision (clock resets, bounces, a
  value the controller chose). It reads the context, the new command and the state, so a jump can
  depend on the decision: the controller records its choice in the command. -/
  reset : K → C → S → S := fun _ _ s => s
  /-- Discrete environment moves during a flow, without a new decision: the flow stops, the
  context changes, and the flow goes on under the same command (an obstacle that changes its
  velocity, a pilot who picks an acceleration that follows the advisory). It reads the command
  in force, so a move can follow it. It can never be forced to help the controller: a cycle
  without interrupts is always a run. By default there are none. -/
  interrupt : K → C → S → SetM K := fun _ _ _ => abort
  /-- The environment can always leave the context as it is. A test in `environment` that reads the
  plant state can therefore never force the environment to help the controller (the exploiting
  controller of Selvaraj et al.). By default a run of the environment that leaves the context as
  it is is found. -/
  environment_stays : ∀ k s, k ∈ SetM.run (environment k s) := by environment_stays
  /-- The controller always has an answer. By default one is found from the facts in scope, such
  as the bounds on the parameters. -/
  controller_total : ∀ k c s time, (SetM.run (controller k c s time)).Nonempty := by
    controller_total

/-! ## Hybrid models

What every model kind shares: a control loop and a flow of `plant`. A flow is one segment: from a
state and the time since the decision, it returns the state where it ends and the time since the
decision there. Time- and event-triggered models are written as one of the kinds of
`TriggeredModel`, which fix the flow. Any other model is written as a
`HybridModel` directly, with its own flow, e.g. one built with `Plant.flowUnder`. Its flow is then
part of the model that a reader has to check, as the evolution domain of a dL model is. -/

/-- A control loop together with the flow of one cycle. -/
structure HybridModel {K S C D : Type} (plant : Plant S C K D) extends ControlLoop K S C where
  /-- One segment of the flow under command `c`: from state `s` when `τ` has passed since the
  decision, the state where it ends and the time since the decision there. -/
  flow : K → C → S → ℝ → SetM (S × ℝ)

/-- A flow of the plant for any duration, in its domain and under a further constraint that may
read the command, e.g. pilot compliance with an advisory. A clock measures the time since the
decision. -/
def Plant.flowUnder {K S C D : Type} [Evolvable D S] (plant : Plant S C K D)
    (constraint : K → C → S → Prop) (k : K) (c : C) (s : S) (τ : ℝ) : SetM (S × ℝ) :=
  evolve (plant.dynamics k c, timeODE)
         (fun (s, _) => plant.domain k s ∧ constraint k c s)
         (s, τ)

namespace HybridModel

variable {K S C D : Type} {plant : Plant S C K D}

/-- The hybrid program. `time` is the time of the run, and `τ` the time since the decision.
Between two decisions the environment may interrupt the flow any number of times; with the default
`interrupt` the inner loop has no runs. -/
def program (h : HybridModel plant) (x : Config K C S) : SetM (Config K C S) := do
  let mut (k, c, s, time) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    k ← h.environment k s
    c ← h.controller k c s time
    s := h.reset k c s
    let mut τ : ℝ := 0
    (s, τ) ← h.flow k c s τ
    let m ← choose ℕ
    for _ in [:m] do
      k ← h.interrupt k c s
      (s, τ) ← h.flow k c s τ
    time := time + τ
  return ⟨k, c, s, time⟩

-- `#show_hp` prints the loop of a model from this source text.
attribute [show_hp_template] program

/-- The flow of one cycle under command `c`: a first segment from the decision, then any number
of interrupts, each followed by another segment. It returns the context, the state and the time
since the decision where it stops. -/
def interruptedFlow (h : HybridModel plant) (k : K) (c : C) (s : S) : SetM (K × S × ℝ) := do
  let mut (k, s, τ) := (k, s, (0 : ℝ))
  (s, τ) ← h.flow k c s τ
  let m ← choose ℕ
  for _ in [:m] do
    k ← h.interrupt k c s
    (s, τ) ← h.flow k c s τ
  return (k, s, τ)

/-- One cycle: environment, decision, reset, flow with its interrupts. The program runs any
number of them (`program_eq`), and the theorems are proved one cycle at a time. -/
def step (h : HybridModel plant) (x : Config K C S) : SetM (Config K C S) := do
  let k ← h.environment x.context x.state
  let c ← h.controller k x.command x.state x.time
  let (k, s, τ) ← h.interruptedFlow k c (h.reset k c x.state)
  return ⟨k, c, s, x.time + τ⟩

/-- Any finite number of cycles: the program, one `step` at a time. -/
def iterate (h : HybridModel plant) (x : Config K C S) : SetM (Config K C S) := do
  let mut x := x
  for _ in [:(← choose ℕ)] do
    x ← h.step x
  return x

/-- From `x`, every environment move and every decision can start its flow, and wherever that
flow is interrupted, it can go on. -/
def Ready (h : HybridModel plant) (x : Config K C S) : Prop :=
  ∀ k ∈ SetM.run (h.environment x.context x.state),
    ∀ c ∈ SetM.run (h.controller k x.command x.state x.time),
      (SetM.run (h.flow k c (h.reset k c x.state) 0)).Nonempty ∧
      ∀ k' s τ, (k', s, τ) ∈ SetM.run (h.interruptedFlow k c (h.reset k c x.state)) →
        ∀ k'' ∈ SetM.run (h.interrupt k' c s), (SetM.run (h.flow k'' c s τ)).Nonempty

/-- Divergence at `x`: runs from `x` reach every time. A time-lock (no run gets past some time)
and Zeno behaviour (infinitely many cycles in bounded time) are failures of this. Outside the
plant's domain no flow can start, so it is required at every `x` in the domain. -/
def Diverges (h : HybridModel plant) (x : Config K C S) : Prop :=
  ∀ T : ℝ, ∃ y ∈ SetM.run (h.program x), x.time + T ≤ y.time

/-- No time-lock at `x`, whatever is decided and whenever the environment interrupts: after
every environment move and every decision the flow can start, after every interrupt of that
flow it can go on, and from where it ends runs reach every time. It gives `Ready` and `Diverges`
at `x`. On the configurations a run reaches it is exactly the two together
(`timeLockFree_iff`). It does not say that every run reaches every time: a decision may have
only a flow of length zero, as long as a later decision gains time. -/
def TimeLockFree (h : HybridModel plant) (x : Config K C S) : Prop :=
  ∀ k ∈ SetM.run (h.environment x.context x.state),
    ∀ c ∈ SetM.run (h.controller k x.command x.state x.time),
      -- after the decision
      (∀ T : ℝ, ∃ y ∈ SetM.run (do
          let (s, τ) ← h.flow k c (h.reset k c x.state) 0
          h.program ⟨k, c, s, x.time + τ⟩),
        x.time + T ≤ y.time) ∧
      -- after every interrupt of its flow
      ∀ k' s' τ', (k', s', τ') ∈ SetM.run (h.interruptedFlow k c (h.reset k c x.state)) →
        ∀ k'' ∈ SetM.run (h.interrupt k' c s'),
          ∀ T : ℝ, ∃ y ∈ SetM.run (do
              let (s, τ) ← h.flow k'' c s' τ'
              h.program ⟨k'', c, s, x.time + τ⟩),
            x.time + T ≤ y.time

/-- A verified safety claim about a model, which cannot hold vacuously. A safety claim speaks
only about the runs a model has. A decision whose flow cannot start ends its run without a
trace, a run that cannot get past some time says nothing about later times, and an empty `pre`
or a trivial `post` makes any claim true. `Verified` rules all of these out:
- `safe`: every run from `pre` stays in `post`.
- `timeLockFree`: whatever the environment and the controller choose on such a run, the flow of the
  decision can start, it can go on after every interrupt, and the run can go on past every time.
  So every decision can be carried out, no interrupt stops a run, there are no time-locks, and no
  run is forced into Zeno behaviour.
- `nontrivial`: some configuration satisfies `pre` and some configuration violates `post`, so
  not every model meets the claim. The two are different configurations: zero cycles reach `x`
  itself, so `safe` gives `post` wherever `pre` holds.

It fixes no proof method: each field is proved on its own. -/
structure Verified (h : HybridModel plant) (pre post : Config K C S → Prop) : Prop where
  safe : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), post y
  timeLockFree : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), h.TimeLockFree y
  nontrivial : ∃ x y, pre x ∧ ¬ post y

/-- The controller is needed for safety (the challenged controller of Selvaraj et al.): with a
relaxed controller in its place the model is unsafe. Without this, a safety claim may rest on
the plant, the environment or what is assumed of an untrusted controller instead of on the
controller's decisions.
- `relaxed`: the controller to compare with. By default it allows any command. That is the
  weakest claim, and it depends on the command type: it holds as soon as some value of `C`
  breaks safety, also one that no actuator could issue or that only upsets bookkeeping kept in
  the command, and it fails if `C` contains only safe commands. Naming a controller, e.g. the
  model's controller without its monitor, says which decisions matter.
- `relaxes`: `relaxed` only adds decisions. Its totality follows from the model's. For the
  default it is filled in.
- `counterexample`: with `relaxed`, some run from `pre` leaves `post`.

Together with safety of the model, the violation needs a decision the model's controller
forbids, so it cannot come from the plant alone (`ControllerNeeded.forbidden_decision`). -/
structure ControllerNeeded (h : HybridModel plant) (pre post : Config K C S → Prop)
    (relaxed : Controller K S C := fun _ _ _ _ => choose C) : Prop where
  relaxes : ∀ k c s time, SetM.run (h.controller k c s time) ⊆ SetM.run (relaxed k c s time) := by
    intro _ _ _ _; exact Set.subset_univ _
  counterexample : ∃ x, pre x ∧ ∃ y ∈ SetM.run (HybridModel.program ({ h with
    controller := relaxed
    controller_total := fun k c s time => (h.controller_total k c s time).mono
      (relaxes k c s time) } :
      HybridModel plant) x), ¬ post y

/-- What the model can still do: whenever `condition` holds on a run from `pre`, the run can go on
and reach `goal`; and `condition` holds on some run from `pre`. A test or an evolution domain can
make a decision impossible, and `Verified` does not notice: a run that never takes a decision
neither stops nor breaks safety. A claim per guarded decision rules this out, with the situation
in which the guard should pass as `condition` and the decision as `goal`.
- `reaches`: from every configuration of a run from `pre` where `condition` holds, some run reaches
  `goal`. It may take several cycles, e.g. a flow that first has to reach the guard.
- `occurs`: `condition` holds on some run from `pre`, so `reaches` is not vacuous. With `reaches`
  it gives a run from `pre` that reaches `goal` (`CanReach.exists_run`).

Which decisions matter, and when they should be possible, is the claim's choice: the model
cannot know which of its decisions are meant to be taken. -/
structure CanReach (h : HybridModel plant) (pre condition goal : Config K C S → Prop) : Prop where
  reaches : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), condition y →
    ∃ z ∈ SetM.run (h.program y), goal z
  occurs : ∃ x, pre x ∧ ∃ y ∈ SetM.run (h.program x), condition y

end HybridModel

/-! ## Triggered models -/

/-- One segment of a triggered flow in context `k` under command `c`, from `s` when `τ` has
passed since the decision: some index `i` is chosen, and the plant evolves inside
`constraints i k c s τ ∧ plant.domain k s`, where a clock measures the time since the decision.
After an interrupt the index is chosen again. -/
def Plant.triggeredFlow {K S C D ι : Type} [Evolvable D S] (plant : Plant S C K D)
    (constraints : ι → K → C → S → ℝ → Prop) (k : K) (c : C) (s : S) (τ : ℝ) :
    SetM (S × ℝ) := do
  let i ← choose ι
  evolve (plant.dynamics k c, timeODE)
    (fun (s, τ) => constraints i k c s τ ∧ plant.domain k s) (s, τ)

/-- A model whose flow is an evolution of the plant inside a closed evolution domain: the domain
of the context together with one of the constraints indexed by `ι`, which may read the context, the
command, the state and the time since the decision. A model with one constraint leaves `ι` at its
default, `Unit`. Because every evolution domain is closed, a run reaches every boundary of it, so
the next decision comes at the latest when the state leaves it. By default closedness is proved
for standard predicates, all at once or by cases on the index, the context or the command. -/
structure TriggeredModel {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    (plant : Plant S C K D) (ι : Type := Unit) extends HybridModel plant where
  /-- The constraints on the flow. -/
  constraints : ι → K → C → S → ℝ → Prop
  /-- Every evolution domain, of the state and the time since the decision, is closed. -/
  closed : ∀ i k c, IsClosed {(s, τ) : S × ℝ | constraints i k c s τ ∧ plant.domain k s} := by
    first
      | (intro _ _ _; event_closed; done)
      | (intro i; cases i <;> (intro _ _; event_closed; done))
      | (intro _ k; cases k <;> (intro _; event_closed; done))
      | (intro _ _ c; cases c <;> (event_closed; done))
      -- again, so that a failure reports the plain goal
      | (intro _ _ _; event_closed)
  flow := plant.triggeredFlow constraints
  /-- The flow is the triggered one. -/
  flow_eq : flow = plant.triggeredFlow constraints := by rfl

namespace TriggeredModel

variable {K S C D ι : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant S C K D}

/-- `m.StaysIn region k c s since`: every flow from `s` in context `k` under command `c`, inside
any of its evolution domains, stays in `region`. It starts when `since` has passed since the
decision, by default at the decision. -/
def StaysIn (m : TriggeredModel plant ι) (region : S → Prop) (k : K) (c : C) (s : S)
    (since : ℝ := 0) : Prop :=
  ∀ i, Ensures (evolve (plant.dynamics k c, timeODE)
      (fun (s, τ) => m.constraints i k c s τ ∧ plant.domain k s))
    (fun (s', τ) => s' = s ∧ τ = since) (fun (s', _) => region s')

/-- The safety argument of a triggered model, as named obligations: every environment move keeps
the invariant, every flow after a decision stays in it, and so does every flow that goes on after
an interrupt. The last holds by default for a model without interrupts. -/
structure Safety (m : TriggeredModel plant ι) (inv : K → C → S → Prop) : Prop where
  environment : ∀ k c s, inv k c s → ∀ k' ∈ SetM.run (m.environment k s), inv k' c s := by
    intro _ _ _ h _ h'; obtain rfl := Set.mem_singleton_iff.mp h'; exact h
  controller : ∀ k c s time, inv k c s → ∀ c' ∈ SetM.run (m.controller k c s time),
    m.StaysIn (inv k c') k c' (m.reset k c' s)
  interrupt : ∀ k c s τ, 0 ≤ τ → inv k c s → ∀ k' ∈ SetM.run (m.interrupt k c s),
    m.StaysIn (inv k' c) k' c s τ := by
    intro _ _ _ _ _ _ _ h
    first
      | exact (h : False).elim
      | fail "the model has interrupts: show that the flow after an interrupt stays in the \
          invariant"

end TriggeredModel

/-! ## Event-triggered models -/

/-- An event-triggered model with the events `E`. Event `e` splits the state space into the regions
named by `Region e`, which may read the context. In every cycle the flow stays in one region of
every event and in the plant's domain, so the next decision comes at the latest when the state
leaves one of them. Where two regions of an event meet only at their boundaries, leaving one is
entering the other, so the controller is called at every crossing.

The evolution domains are the combinations of the regions of the events: a model states the
regions of each event, not their combinations. Each region is closed within the plant's domain,
and the regions of each event cover it, so the events never keep a flow from starting. By default
closedness is proved for standard predicates, all at once or by cases on the event and the region,
and coverage for regions that are an enumeration, by arithmetic on their disjunction.
-/
structure EventTriggeredModel {K S C D E : Type} [TopologicalSpace S] [Evolvable D S]
    [Nonempty E] (plant : Plant S C K D) (Region : E → Type)
    extends TriggeredModel plant ((e : E) → Region e) where
  /-- Where region `i` of event `e` holds. -/
  regions : (e : E) → Region e → K → S → Prop
  constraints regionOf k _ s _ := ∀ e, regions e (regionOf e) k s
  /-- The evolution domain of a choice of regions is the conjunction of the chosen regions. -/
  constraints_eq : constraints = fun regionOf k _ s _ => ∀ e, regions e (regionOf e) k s := by rfl
  /-- Every region of every event is closed within the plant's domain. -/
  regions_closed : ∀ e i k, IsClosed {s | regions e i k s ∧ plant.domain k s} := by
    first
      | (intro _ _ _; event_closed; done)
      | (intro _ i; cases i <;> (intro _; event_closed; done))
      | (intro e; cases e <;> (first
          | (intro _ _; event_closed; done)
          | (intro i; cases i <;> (intro _; event_closed; done))))
      | (intro _ _ k; cases k <;> (event_closed; done))
      -- again, so that a failure reports the plain goal
      | (intro _ _ _; event_closed)
  closed := fun regionOf k _ => by
    subst constraints_eq
    exact (CPSLib.isClosed_forall_and
      fun e => regions_closed e (regionOf e) k).preimage continuous_fst
  /-- The regions of every event cover the plant's domain. By default for regions that are an
  enumeration (`Bool`, `inductive Zone | low | gate | high`): one of them holds. -/
  covers_whole : ∀ e k s, plant.domain k s → ∃ i, regions e i k s := by regions_cover
  /-- The environment never interrupts a flow, so the controller is asked at every event: a flow
  that went on after an interrupt could cross into another region without a decision. -/
  interrupt_eq : interrupt = fun _ _ _ => abort := by rfl

/-- A simple event-triggered model with the events `E`, `Unit` for a single event. Every event has
an event region and the region along and beyond its boundary, by default the closure of the
complement of the event region. In every cycle the flow stays on one side of every event: inside
the event regions until the first event, and along and beyond the boundary of the events it has
reached. Closedness and coverage are proved by the defaults for standard predicates. -/
structure SimpleEventTriggeredModel {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    (plant : Plant S C K D) (E : Type) [Nonempty E]
    extends EventTriggeredModel plant (fun _ : E => Bool) where
  /-- The event regions: the flow runs inside all of them until the first event. -/
  events : E → K → S → Prop
  /-- Where the flow runs along and beyond the boundary of an event. By default the closure of the
  complement of its event region. -/
  beyond : E → K → S → Prop := fun e k s => s ∈ closure {s' | ¬ events e k s'}
  regions e b k s := if b then events e k s else beyond e k s
  /-- The regions of an event are its event region (`true`) and the region beyond it (`false`). -/
  regions_eq : regions = fun e b k s => if b then events e k s else beyond e k s := by rfl
  regions_closed := by
    first
      | (intro _ b; cases b <;>
          (intro _; simp only [Bool.false_eq_true, ↓reduceIte]; event_closed; done))
      | (intro e; cases e <;> intro b <;> cases b <;>
          (intro _; simp only [Bool.false_eq_true, ↓reduceIte]; event_closed; done))
      -- again, so that a failure reports the plain goal
      | (intro _ b; cases b <;>
          (intro _; simp only [Bool.false_eq_true, ↓reduceIte]; event_closed))
  covers_whole := by
    apply CPSLib.ModelObligations.covers_events_beyond
    first
      | (intro _; covers_whole; done)
      | (intro e; cases e <;> (covers_whole; done))
      | (intro _; covers_whole)

namespace SimpleEventTriggeredModel

variable {K S C D E : Type} [TopologicalSpace S] [Evolvable D S] [Nonempty E]
  {plant : Plant S C K D}

/-- `m.KeepsRegion e k c s`: a flow that starts at `s` on or beyond the boundary of event `e` under
command `c` stays in the event region of `e`. It holds trivially when `s` is strictly inside. -/
def KeepsRegion (m : SimpleEventTriggeredModel plant E) (e : E) (k : K) (c : C) (s : S) : Prop :=
  Ensures (evolve (plant.dynamics k c)
      (fun s => m.beyond e k s ∧ plant.domain k s))
    (fun s' => s' = s) (m.events e k)

/-- The safety argument of a simple event-triggered model: the invariant is "inside every event
region", with one flow obligation per event, the same as for a model with that event alone. -/
structure Safety (m : SimpleEventTriggeredModel plant E) : Prop where
  environment : ∀ k s, (∀ e, m.events e k s) →
    ∀ k' ∈ SetM.run (m.environment k s), ∀ e, m.events e k' s := by
    intro _ _ h _ h'; obtain rfl := Set.mem_singleton_iff.mp h'; exact h
  controller : ∀ k c s time, (∀ e, m.events e k s) →
    ∀ c' ∈ SetM.run (m.controller k c s time), ∀ e, m.KeepsRegion e k c' (m.reset k c' s)

end SimpleEventTriggeredModel

/-! ## Time-triggered models -/

/-- A time-triggered model: the command bounds how long its flow may run. The time constraint
reads the context, the command and the time since the decision, e.g. a bound recorded in the command
for the time an ODE may still run. -/
structure TimeTriggeredModel {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    (plant : Plant S C K D) extends TriggeredModel plant where
  /-- How long the flow may run after the decision. -/
  timeConstraint : K → C → ℝ → Prop
  constraints _ k c _ τ := timeConstraint k c τ
  /-- The only constraint is the time constraint. -/
  constraints_eq : constraints = fun _ k c _ τ => timeConstraint k c τ := by rfl

/-- `plant.StaysIn region period k c s`: flowing from `s` under command `c` for at most
`period` never leaves `region`. -/
def Plant.StaysIn {K S C D : Type} [Evolvable D S] (plant : Plant S C K D)
    (region : S → Prop) (period : PosReal) (k : K) (c : C) (s : S) : Prop :=
  Ensures (evolve (plant.dynamics k c, timeODE)
      (fun (s, τ) => τ ≤ (period : ℝ) ∧ plant.domain k s))
    (fun (s', τ) => s' = s ∧ τ = 0) (fun (s', _) => region s')

/-- A simple time-triggered model: the next decision comes at the latest after `period`. -/
structure SimpleTimeTriggeredModel {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    (plant : Plant S C K D) extends TimeTriggeredModel plant where
  period : PosReal
  timeConstraint _ _ τ := τ ≤ (period : ℝ)
  /-- The time constraint is the period. -/
  timeConstraint_eq : timeConstraint = fun _ _ τ => τ ≤ (period : ℝ) := by rfl

namespace SimpleTimeTriggeredModel

variable {K S C D : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant S C K D}

/-- The safety argument of a simple time-triggered model, as named obligations. A flow that goes
on after an interrupt runs for less than a period, so its obligation is the one of a decision;
it holds by default for a model without interrupts. -/
structure Safety (m : SimpleTimeTriggeredModel plant) (inv : K → C → S → Prop) : Prop where
  environment : ∀ k c s, inv k c s → ∀ k' ∈ SetM.run (m.environment k s), inv k' c s := by
    intro _ _ _ h _ h'; obtain rfl := Set.mem_singleton_iff.mp h'; exact h
  controller : ∀ k c s time, inv k c s → ∀ c' ∈ SetM.run (m.controller k c s time),
    plant.StaysIn (inv k c') m.period k c' (m.reset k c' s)
  interrupt : ∀ k c s, inv k c s → ∀ k' ∈ SetM.run (m.interrupt k c s),
    plant.StaysIn (inv k' c) m.period k' c s := by
    intro _ _ _ _ _ h
    first
      | exact (h : False).elim
      | fail "the model has interrupts: show that the flow after an interrupt stays in the \
          invariant"

end SimpleTimeTriggeredModel

/-! ## Controller combinators

Each builds a `Controller`. Their totality theorems (`withFallback_total`, `monitored_total`,
`observing_total`, `forEach_total`) are in `CPSLib.Stdlib.ModelFacts`. -/

namespace Controller

variable {K S C : Type}

/-- A nominal controller next to a `fallback` that is always available, written
`nominal.withFallback fallback`. Totality follows from the fallback alone
(`withFallback_total`), so the nominal part can be changed without a new totality proof. -/
def withFallback (nominal fallback : Controller K S C) : Controller K S C := fun k c s time =>
  fallback k c s time <|> nominal k c s time

/-- Only the decisions of `nominal` that the guard permits, written `nominal.withGuard permits`.
Dropping the guard only adds decisions (`withGuard_subset`). -/
def withGuard (nominal : Controller K S C) (permits : K → S → C → Prop) : Controller K S C :=
  fun k c s time => do
    let a ← nominal k c s time
    ensure (permits k s a)
    return a

/-- An untrusted controller behind a monitor. `proposals` is the untrusted controller, written
with whatever is assumed of it. A proposal is passed on only if the monitor `permits` it, and
`fallback` is always available. `proposals.withFallback fallback` is the same controller
without its monitor: the `relaxed` controller of `HybridModel.ControllerNeeded`
(`monitored_subset`). -/
def monitored (fallback proposals : Controller K S C) (permits : K → S → C → Prop) :
    Controller K S C :=
  (proposals.withGuard permits).withFallback fallback

/-- Sensing: the controller sees the plant only through a measurement. -/
def observing {O : Type} (sense : K → S → SetM O) (ctrl : Controller K O C) :
    Controller K S C := fun k c s time => do
  let o ← sense k s
  ctrl k c o time

/-- A population: every active agent decides for itself from the same state, and inactive
agents keep their command. -/
noncomputable def forEach {I A : Type} (active : K → Set I) (agent : I → Controller K S A) :
    Controller K S (I → A) := fun k c s time => chooseFrom {a |
  (∀ i ∈ active k, a i ∈ SetM.run (agent i k (c i) s time)) ∧
    ∀ i, i ∉ active k → a i = c i}

end Controller

end CPSLib
