import CPSLib.Stdlib.Refinement
import CPSLib.Tactic.EventRegion

/-!
# Triggered Plant API (Layers 1 & 2)

A layered API for modeling event-triggered, time-triggered, and MPC hybrid programs from a
shared physical `Plant`, written in readable imperative `do` notation.

Invariants enforced by construction:
- `PosReal` ensures time-triggered delay bounds are strictly positive (`0 < ε`), preventing
  vacuous abortion (`ε < 0`) and frozen time (`ε = 0`).
- `EventRegions` requires `eventRegion` to be closed (`closed_event`) and `outsideRegion`
  to cover its topological closed complement (`outside_covers`), preventing boundary-blocking
  vacuity. Both proof obligations are discharged automatically for standard algebraic
  predicates by `event_closed` and `event_outside_covers`.
- `EventModel plant` and `TimedModel plant` bundle the controller, regions/delay, and a
  controller totality certificate (`total`, discharged automatically under `bounds` by
  `controller_total`), exposing a transparent `.program` method.
- `EventModel.toMPC` automatically generates the Layer 2 implicit MPC model (`MPCModel plant`)
  directly from an `EventModel` and a `maxDelay`, with automatic refinement `toMPC_refines`.
-/

namespace CPSLib

open CPSLib.Refinement

/-- Strictly positive real numbers, used for time-triggered maximum reaction delays. -/
abbrev PosReal := { ε : ℝ // 0 < ε }

/-- A physical plant separating controlled continuous dynamics from its physical evolution
domain `domain` (e.g. `0 ≤ v`). -/
structure Plant (S C D : Type) where
  dynamics : C → D
  domain : S → Prop

/-- `plant.StaysIn region maxDelay st u` holds when every endpoint of a bounded evolution
from `st` with fixed control `u` lies in `region`. The clock starts at zero, and the evolution
must stay in `plant.domain` with the clock at most `maxDelay`.

The supplied `region` can be an event region or an invariant used in a refinement proof. -/
def Plant.StaysIn {S C D : Type} [Evolvable D S] (plant : Plant S C D)
    (region : S → Prop) (maxDelay : PosReal) (st : S) (u : C) : Prop :=
  TimedFlowStaysInEventRegion (plant.dynamics u) plant.domain region maxDelay st

/-- The topological closure of the states where `eventRegion` fails. -/
def closedComplement {S : Type} [TopologicalSpace S] (eventRegion : S → Prop) : S → Prop :=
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
    unfold closedComplement; event_outside_covers

namespace EventRegions

variable {S : Type} [TopologicalSpace S]

/-- Every state lies in `eventRegion` or `outsideRegion`. -/
theorem mem_event_or_outside (r : EventRegions S) (st : S) :
    r.eventRegion st ∨ r.outsideRegion st := by
  by_cases h : r.eventRegion st
  · exact Or.inl h
  · exact Or.inr (r.outside_covers st (subset_closure h))

/-- Every boundary point of `eventRegion` lies in `eventRegion`. -/
theorem mem_event_of_frontier (r : EventRegions S) {st : S}
    (h : st ∈ frontier {s | r.eventRegion s}) : r.eventRegion st := by
  have hcl : st ∈ closure {s | r.eventRegion s} := h.1
  rwa [r.closed_event.closure_eq] at hcl

/-- Every boundary point of `eventRegion` lies in `outsideRegion`. -/
theorem mem_outside_of_frontier (r : EventRegions S) {st : S}
    (h : st ∈ frontier {s | r.eventRegion s}) : r.outsideRegion st := by
  apply r.outside_covers
  have hnot : st ∈ closure ({s | r.eventRegion s}ᶜ) := by
    rw [← frontier_compl] at h
    exact h.1
  simpa [closedComplement, Set.compl_def] using hnot

end EventRegions

/-! ### Layer 1: Event-Triggered and Time-Triggered Models -/

/-- An event-triggered hybrid model over `plant`, bundling its `EventRegions`, imperative
controller, and totality proof `total` (discharged automatically under `bounds` by
`controller_total`). -/
structure EventModel {S C D : Type} [TopologicalSpace S] (plant : Plant S C D) where
  regions : EventRegions S
  controller : S → SetM C
  bounds : Prop := True
  total : bounds → ∀ st, plant.domain st → (SetM.run (controller st)).Nonempty := by
    controller_total

/-- A time-triggered hybrid model over `plant`, supplying the same strictly positive `maxDelay`
to the controller and the continuous phase, together with its totality proof `total`. -/
structure TimedModel {S C D : Type} (plant : Plant S C D) where
  maxDelay : PosReal
  controller : PosReal → S → SetM C
  bounds : Prop := True
  total : bounds → ∀ st, plant.domain st → (SetM.run (controller maxDelay st)).Nonempty := by
    controller_total

/-- Layer 2 implicit MPC time-triggered model, generated by `EventModel.toMPC`.

The controller filters event-triggered choices to those that keep the plant in the event region
for the allowed delay. It aborts at a state where no choice passes that guard, so the model needs
no controller totality certificate. Under a refinement invariant, a concrete `TimedModel` can
establish controller non-deadlock by supplying a choice that the MPC controller accepts. -/
structure MPCModel {S C D : Type} [TopologicalSpace S] (plant : Plant S C D) where
  regions : EventRegions S
  eventController : S → SetM C
  maxDelay : PosReal

namespace EventModel

variable {S C D : Type} [Inhabited C] [TopologicalSpace S] [Evolvable D S]
  {plant : Plant S C D}

/-- Transparent imperative event-triggered hybrid program over `(S × C × ℝ)`. -/
def program (e : EventModel plant)
    (st : S) (u : C := default) (t : ℝ := 0) : SetM (S × C × ℝ) := do
  let mut (st, u, t) := (st, u, t)
  let n ← choose ℕ
  for _ in [:n] do
    u ← e.controller st
    (st, t) ← evolve (ode := (plant.dynamics u, timeODE))
                     (domain := fun (st, _) => e.regions.eventRegion st ∧ plant.domain st)
                     (st, 0)
              <|>
              evolve (ode := (plant.dynamics u, timeODE))
                     (domain := fun (st, _) => e.regions.outsideRegion st ∧ plant.domain st)
                     (st, 0)
  return (st, u, t)

omit [Inhabited C] [Evolvable D S] in
/-- Automatically generate the Layer 2 implicit MPC model from an `EventModel` and `maxDelay`. -/
def toMPC (e : EventModel plant) (maxDelay : PosReal) : MPCModel plant where
  regions := e.regions
  eventController := e.controller
  maxDelay := maxDelay

end EventModel

namespace TimedModel

variable {S C D : Type} [Inhabited C] [Evolvable D S] {plant : Plant S C D}

/-- Transparent imperative time-triggered hybrid program over `(S × C × ℝ)`. -/
def program (m : TimedModel plant)
    (st : S) (u : C := default) (t : ℝ := 0) : SetM (S × C × ℝ) := do
  let mut (st, u, t) := (st, u, t)
  let n ← choose ℕ
  for _ in [:n] do
    u ← m.controller m.maxDelay st
    (st, t) ← evolve (ode := (plant.dynamics u, timeODE))
                     (domain := fun (st, t) => t ≤ m.maxDelay ∧ plant.domain st)
                     (st, 0)
  return (st, u, t)

/-- Time-triggered refinement of event-triggered control on the same `Plant`. -/
theorem refines_event [TopologicalSpace S]
    (m : TimedModel plant) (e : EventModel plant)
    {invariant : S → Prop}
    (st : S) (u : C := default) (t : ℝ := 0) (hInitial : invariant st)
    (hRegion : ∀ st, invariant st → e.regions.eventRegion st)
    (hControl : ∀ st, plant.domain st → invariant st →
      SetM.run (m.controller m.maxDelay st) ⊆ SetM.run (e.controller st))
    (hFlow : ∀ st u, plant.domain st → invariant st →
      u ∈ SetM.run (m.controller m.maxDelay st) →
      plant.StaysIn invariant m.maxDelay st u) :
    SetM.run (m.program st u t) ⊆ SetM.run (e.program st u t) := by
  simpa only [TimedModel.program, EventModel.program, inLoop, timedFlow, eventFlow, Prod.mk.eta,
      bind_pure]
    using timedLoop_refines_eventLoop (ode := plant.dynamics)
      (domain := plant.domain) (eventRegion := e.regions.eventRegion)
      (complementRegion := e.regions.outsideRegion) (ε := m.maxDelay)
      st u t hInitial hRegion hControl hFlow

/-- Transfer any safety postcondition proved for an `EventModel` directly to a `TimedModel`. -/
theorem ensures_of_event [TopologicalSpace S]
    (m : TimedModel plant) (e : EventModel plant)
    {invariant : S → Prop} {pre post : S × C × ℝ → Prop}
    (hEvent : Ensures (fun st u t => e.program st u t) pre post)
    (hInitial : ∀ st, pre st → invariant st.1)
    (hRegion : ∀ st, invariant st → e.regions.eventRegion st)
    (hControl : ∀ st, plant.domain st → invariant st →
      SetM.run (m.controller m.maxDelay st) ⊆ SetM.run (e.controller st))
    (hFlow : ∀ st u, plant.domain st → invariant st →
      u ∈ SetM.run (m.controller m.maxDelay st) →
      plant.StaysIn invariant m.maxDelay st u) :
    Ensures (fun st u t => m.program st u t) pre post :=
  Ensures.of_refines hEvent fun ⟨st, u, t⟩ hPre =>
    m.refines_event e st u t (hInitial (st, u, t) hPre) hRegion hControl hFlow

end TimedModel

/-! ### Layer 2: Event-First MPC Time-Triggered Generation (dRL §8.1–8.2) -/

namespace MPCModel

variable {S C D : Type} [Inhabited C] [TopologicalSpace S] [Evolvable D S]
  {plant : Plant S C D}

omit [Inhabited C] in
/-- Implicit MPC time-triggered controller: filters `eventController` to controls whose
time-bounded flow stays in `regions.eventRegion`. -/
def controller (m : MPCModel plant) (st : S) : SetM C := do
  let u ← m.eventController st
  ensure (plant.StaysIn m.regions.eventRegion m.maxDelay st u)
  return u

omit [Inhabited C] in
theorem mem_controller_iff (m : MPCModel plant) {st : S} {u : C} :
    u ∈ SetM.run (m.controller st) ↔
      u ∈ SetM.run (m.eventController st) ∧
      plant.StaysIn m.regions.eventRegion m.maxDelay st u := by
  change u ∈ ⋃ u' ∈ SetM.run (m.eventController st),
    ⋃ _x ∈ {x : Unit | plant.StaysIn m.regions.eventRegion m.maxDelay st u'},
      ({u'} : Set C) ↔ _
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u', hu', _, hFlow, rfl⟩
    exact ⟨hu', hFlow⟩
  · rintro ⟨hu, hFlow⟩
    exact ⟨u, hu, (), hFlow, rfl⟩

/-- Transparent imperative MPC time-triggered hybrid program over `(S × C × ℝ)`. -/
def program (m : MPCModel plant)
    (st : S) (u : C := default) (t : ℝ := 0) : SetM (S × C × ℝ) := do
  let mut (st, u, t) := (st, u, t)
  let n ← choose ℕ
  for _ in [:n] do
    u ← m.controller st
    (st, t) ← evolve (ode := (plant.dynamics u, timeODE))
                     (domain := fun (st, t) => t ≤ m.maxDelay ∧ plant.domain st)
                     (st, 0)
  return (st, u, t)

end MPCModel

namespace EventModel

variable {S C D : Type} [Inhabited C] [TopologicalSpace S] [Evolvable D S]
  {plant : Plant S C D}

/-- `e.toMPC maxDelay` automatically refines `e` from any state in `e.regions.eventRegion`,
with zero controller, invariant, or ODE proof obligations. -/
theorem toMPC_refines (e : EventModel plant) (maxDelay : PosReal)
    (st : S) (u : C := default) (t : ℝ := 0) (hInitial : e.regions.eventRegion st) :
    SetM.run ((e.toMPC maxDelay).program st u t) ⊆ SetM.run (e.program st u t) := by
  simpa only [MPCModel.program, EventModel.program, EventModel.toMPC, inLoop, timedFlow, eventFlow,
      Prod.mk.eta, bind_pure]
    using timedLoop_refines_eventLoop (ode := plant.dynamics)
      (domain := plant.domain) (eventRegion := e.regions.eventRegion)
      (complementRegion := e.regions.outsideRegion) (ε := maxDelay)
      (timeController := (e.toMPC maxDelay).controller)
      (eventController := e.controller)
      st u t hInitial (fun _ h => h)
      (fun _ _ _ _ hu => ((e.toMPC maxDelay).mem_controller_iff.mp hu).1)
      (fun _ _ _ _ hu => ((e.toMPC maxDelay).mem_controller_iff.mp hu).2)

/-- Transfer any safety property from `e` automatically to `e.toMPC maxDelay`. -/
theorem toMPC_ensures (e : EventModel plant) (maxDelay : PosReal)
    {pre post : S × C × ℝ → Prop}
    (hEvent : Ensures (fun st u t => e.program st u t) pre post)
    (hInitial : ∀ st, pre st → e.regions.eventRegion st.1) :
    Ensures (fun st u t => (e.toMPC maxDelay).program st u t) pre post :=
  Ensures.of_refines hEvent fun ⟨st, u, t⟩ hPre =>
    e.toMPC_refines maxDelay st u t (hInitial (st, u, t) hPre)

end EventModel

namespace TimedModel

variable {S C D : Type} [Inhabited C] [TopologicalSpace S] [Evolvable D S]
  {plant : Plant S C D}

/-- Concrete `TimedModel` refines an `MPCModel` using an inductive proof-time
`invariant ⊆ mpc.regions.eventRegion`. -/
theorem refines_mpc_of_invariant
    (m : TimedModel plant) (mpc : MPCModel plant)
    {invariant : S → Prop}
    (st : S) (u : C := default) (t : ℝ := 0) (hInitial : invariant st)
    (hRegion : ∀ st, invariant st → mpc.regions.eventRegion st)
    (hControl : ∀ st, plant.domain st → invariant st →
      SetM.run (m.controller m.maxDelay st) ⊆ SetM.run (mpc.eventController st))
    (hFlow : ∀ st u, plant.domain st → invariant st →
      u ∈ SetM.run (m.controller m.maxDelay st) →
      plant.StaysIn invariant m.maxDelay st u)
    (hDelay : m.maxDelay = mpc.maxDelay := by rfl) :
    SetM.run (m.program st u t) ⊆ SetM.run (mpc.program st u t) := by
  have hRef :
      SetM.run (inLoop (m.controller m.maxDelay)
        (timedFlow plant.dynamics plant.domain m.maxDelay) st u t) ⊆
      SetM.run (inLoop mpc.controller
        (timedFlow plant.dynamics plant.domain mpc.maxDelay) st u t) := by
    let stepT (s : S × C × ℝ) : SetM (S × C × ℝ) := do
      let u' ← m.controller m.maxDelay s.1
      let res ← timedFlow plant.dynamics plant.domain m.maxDelay s.1 u'
      return (res.1, u', res.2)
    let stepM (s : S × C × ℝ) : SetM (S × C × ℝ) := do
      let u' ← mpc.controller s.1
      let res ← timedFlow plant.dynamics plant.domain mpc.maxDelay s.1 u'
      return (res.1, u', res.2)
    intro result hRun
    have hIn : ∀ n : ℕ, ∀ s ∈ SetM.run (ForIn.forIn [:n] (st, u, t) (fun _ s => do
          let s' ← stepT s
          return ForInStep.yield s')),
        s ∈ SetM.run (ForIn.forIn [:n] (st, u, t) (fun _ s => do
          let s' ← stepM s
          return ForInStep.yield s')) ∧ invariant s.1 := by
      intro n
      induction n with
      | zero =>
        intro s hs
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hs ⊢
        rw [Set.mem_singleton_iff.mp hs]
        exact ⟨Set.mem_singleton (st, u, t), hInitial⟩
      | succ n ih =>
        intro s' hs'
        rw [forIn_range_succ] at hs' ⊢
        change s' ∈ ⋃ mid ∈ SetM.run (ForIn.forIn [:n] (st, u, t) (fun _ s => do
            let s' ← stepT s; return ForInStep.yield s')), SetM.run (stepT mid) at hs'
        simp only [Set.mem_iUnion] at hs'
        obtain ⟨mid, hMid, hMidStep⟩ := hs'
        obtain ⟨hMidMpc, hMidInv⟩ := ih mid hMid
        change s' ∈ ⋃ a' ∈ SetM.run (m.controller m.maxDelay mid.1),
          ⋃ xt ∈ SetM.run (timedFlow plant.dynamics plant.domain m.maxDelay mid.1 a'),
            ({(xt.1, a', xt.2)} : Set (S × C × ℝ)) at hMidStep
        simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hMidStep
        obtain ⟨a', hChoice, ⟨sEnd, tEnd⟩, hTimed, hEqEnd⟩ := hMidStep
        rw [hEqEnd]
        have hEvol := hTimed
        simp only [timedFlow, Prod.mk.eta, bind_pure] at hEvol
        have hDom : plant.domain mid.1 :=
          (SemanticODE.evolveSemantic_domain_at_start
            (Evolvable.denotation (plant.dynamics a', timeODE)) _ hEvol).2
        have hPres := hFlow mid.1 a' hDom hMidInv hChoice
        have hMpcChoice : a' ∈ SetM.run (mpc.controller mid.1) := by
          rw [mpc.mem_controller_iff, ← hDelay]
          exact ⟨hControl mid.1 hDom hMidInv hChoice,
            fun init hInit fin hFin => hRegion fin.1 (hPres init hInit fin hFin)⟩
        refine ⟨?_, hPres (mid.1, 0) ⟨rfl, rfl⟩ (sEnd, tEnd) hEvol⟩
        change (sEnd, a', tEnd) ∈ ⋃ mid' ∈ SetM.run (ForIn.forIn [:n] (st, u, t) (fun _ s => do
            let s' ← stepM s; return ForInStep.yield s')), SetM.run (stepM mid')
        simp only [Set.mem_iUnion]
        refine ⟨mid, hMidMpc, ?_⟩
        change (sEnd, a', tEnd) ∈ ⋃ a'' ∈ SetM.run (mpc.controller mid.1),
          ⋃ xt ∈ SetM.run (timedFlow plant.dynamics plant.domain mpc.maxDelay mid.1 a''),
            ({(xt.1, a'', xt.2)} : Set (S × C × ℝ))
        simp only [Set.mem_iUnion, Set.mem_singleton_iff]
        exact ⟨a', hMpcChoice, (sEnd, tEnd), hDelay ▸ hTimed, rfl⟩
    have hRun' : result ∈ SetM.run (do
        let n ← choose ℕ
        ForIn.forIn [:n] (st, u, t) (fun _ s => do
          let s' ← stepT s
          return ForInStep.yield s')) := by
      simpa only [inLoop, stepT, bind_assoc, Prod.mk.eta, bind_pure, pure_bind] using hRun
    change result ∈ ⋃ n ∈ (Set.univ : Set ℕ),
      SetM.run (ForIn.forIn [:n] (st, u, t) (fun _ s => do
        let s' ← stepT s; return ForInStep.yield s')) at hRun'
    simp only [Set.mem_iUnion, Set.mem_univ, exists_prop, true_and] at hRun'
    obtain ⟨n, hn⟩ := hRun'
    suffices hGoal : result ∈ SetM.run (do
        let m' ← choose ℕ
        ForIn.forIn [:m'] (st, u, t) (fun _ s => do
          let s' ← stepM s
          return ForInStep.yield s')) by
      simpa only [inLoop, stepM, bind_assoc, Prod.mk.eta, bind_pure, pure_bind] using hGoal
    change result ∈ ⋃ m' ∈ (Set.univ : Set ℕ),
      SetM.run (ForIn.forIn [:m'] (st, u, t) (fun _ s => do
        let s' ← stepM s; return ForInStep.yield s'))
    simp only [Set.mem_iUnion, Set.mem_univ, exists_prop, true_and]
    exact ⟨n, (hIn n result hn).1⟩
  simpa only [TimedModel.program, MPCModel.program, inLoop, timedFlow, Prod.mk.eta, bind_pure]
    using hRef

/-- Any concrete `TimedModel` refines an `MPCModel` via a pure 1-step controller inclusion
`m.controller ⊆ mpc.controller` (when `mpc.regions.eventRegion` itself is inductive). -/
theorem refines_mpc
    (m : TimedModel plant) (mpc : MPCModel plant)
    (st : S) (u : C := default) (t : ℝ := 0) (hInitial : mpc.regions.eventRegion st)
    (hStep : ∀ st, plant.domain st → mpc.regions.eventRegion st →
      SetM.run (m.controller m.maxDelay st) ⊆ SetM.run (mpc.controller st))
    (hDelay : m.maxDelay = mpc.maxDelay := by rfl) :
    SetM.run (m.program st u t) ⊆ SetM.run (mpc.program st u t) :=
  m.refines_mpc_of_invariant mpc st u t hInitial (fun _ h => h)
    (fun st hDom hE _ hu => (mpc.mem_controller_iff.mp (hStep st hDom hE hu)).1)
    (fun st _ hDom hE hu => hDelay ▸ (mpc.mem_controller_iff.mp (hStep st hDom hE hu)).2)
    hDelay

/-- Transfer any safety property from an `MPCModel` to a concrete `TimedModel`. -/
theorem ensures_of_mpc
    (m : TimedModel plant) (mpc : MPCModel plant)
    {pre post : S × C × ℝ → Prop}
    (hMpc : Ensures (fun st u t => mpc.program st u t) pre post)
    (hInitial : ∀ st, pre st → mpc.regions.eventRegion st.1)
    (hStep : ∀ st, plant.domain st → mpc.regions.eventRegion st →
      SetM.run (m.controller m.maxDelay st) ⊆ SetM.run (mpc.controller st))
    (hDelay : m.maxDelay = mpc.maxDelay := by rfl) :
    Ensures (fun st u t => m.program st u t) pre post :=
  Ensures.of_refines hMpc fun ⟨st, u, t⟩ hPre =>
    m.refines_mpc mpc st u t (hInitial (st, u, t) hPre) hStep hDelay

end TimedModel

end CPSLib
