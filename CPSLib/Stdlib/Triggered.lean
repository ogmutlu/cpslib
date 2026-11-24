import CPSLib.Stdlib.Refinement
import CPSLib.Tactic.EventRegion

/-!
# Triggered Plant API

An API for modeling event-triggered and time-triggered hybrid programs from a shared physical
`Plant`, written in readable imperative `do` notation.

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
- `controller_refines` discharges controller inclusion automatically during refinement, and
  `Plant.staysIn_pos_of_reserve` / `Plant.staysIn_nonneg_of_reserve` streamline countdown-margin
  flow proofs.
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

/-- Prove `plant.StaysIn (fun s => 0 < margin s) maxDelay st u` by supplying a nonnegative
countdown `reserve : S × ℝ → ℝ` such that `margin s - reserve (s, t)` starts positive at `(st, 0)`
and has nonnegative derivative `deriv` along the ODE while `t ≤ maxDelay`. -/
theorem Plant.staysIn_pos_of_reserve {S C D : Type} [Evolvable D S]
    (plant : Plant S C D) (maxDelay : PosReal) {st : S} {u : C}
    (margin : S → ℝ) (reserve deriv : S × ℝ → ℝ)
    (hPrime : HasPrime (Evolvable.denotation (plant.dynamics u, timeODE))
      (fun (s, t) => t ≤ (maxDelay : ℝ) ∧ plant.domain s)
      (fun (s, t) => margin s - reserve (s, t)) deriv)
    (hInit : reserve (st, 0) < margin st)
    (hDeriv : ∀ s (t : ℝ), t ≤ (maxDelay : ℝ) → plant.domain s → 0 ≤ deriv (s, t))
    (hReserve : ∀ s (t : ℝ), t ≤ (maxDelay : ℝ) → plant.domain s → 0 ≤ reserve (s, t)) :
    plant.StaysIn (fun s => 0 < margin s) maxDelay st u := by
  unfold Plant.StaysIn TimedFlowStaysInEventRegion
  apply dC (cut := fun (s, t) => 0 < margin s - reserve (s, t))
  · apply dIgt (fun (s, t) => margin s - reserve (s, t)) deriv hPrime
    · rintro ⟨s, t⟩ ⟨rfl, rfl⟩
      exact sub_pos.mpr hInit
    · rintro ⟨s, t⟩ ⟨ht, hdom⟩
      exact hDeriv s t ht hdom
  · exact dW fun ⟨s, t⟩ ⟨⟨ht, hdom⟩, hPos⟩ =>
      hPos.trans_le (sub_le_self _ (hReserve s t ht hdom))

/-- Non-strict twin of `Plant.staysIn_pos_of_reserve` for `0 ≤ margin s`. -/
theorem Plant.staysIn_nonneg_of_reserve {S C D : Type} [Evolvable D S]
    (plant : Plant S C D) (maxDelay : PosReal) {st : S} {u : C}
    (margin : S → ℝ) (reserve deriv : S × ℝ → ℝ)
    (hPrime : HasPrime (Evolvable.denotation (plant.dynamics u, timeODE))
      (fun (s, t) => t ≤ (maxDelay : ℝ) ∧ plant.domain s)
      (fun (s, t) => margin s - reserve (s, t)) deriv)
    (hInit : reserve (st, 0) ≤ margin st)
    (hDeriv : ∀ s (t : ℝ), t ≤ (maxDelay : ℝ) → plant.domain s → 0 ≤ deriv (s, t))
    (hReserve : ∀ s (t : ℝ), t ≤ (maxDelay : ℝ) → plant.domain s → 0 ≤ reserve (s, t)) :
    plant.StaysIn (fun s => 0 ≤ margin s) maxDelay st u := by
  unfold Plant.StaysIn TimedFlowStaysInEventRegion
  apply dC (cut := fun (s, t) => 0 ≤ margin s - reserve (s, t))
  · apply dIge (fun (s, t) => margin s - reserve (s, t)) deriv hPrime
    · rintro ⟨s, t⟩ ⟨rfl, rfl⟩
      exact sub_nonneg.mpr hInit
    · rintro ⟨s, t⟩ ⟨ht, hdom⟩
      exact hDeriv s t ht hdom
  · exact dW fun ⟨s, t⟩ ⟨⟨ht, hdom⟩, hNonneg⟩ =>
      hNonneg.trans (sub_le_self _ (hReserve s t ht hdom))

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

/-! ### Event-Triggered and Time-Triggered Models -/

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
      SetM.run (m.controller m.maxDelay st) ⊆ SetM.run (e.controller st) := by
        controller_refines)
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
      SetM.run (m.controller m.maxDelay st) ⊆ SetM.run (e.controller st) := by
        controller_refines)
    (hFlow : ∀ st u, plant.domain st → invariant st →
      u ∈ SetM.run (m.controller m.maxDelay st) →
      plant.StaysIn invariant m.maxDelay st u) :
    Ensures (fun st u t => m.program st u t) pre post :=
  Ensures.of_refines hEvent fun ⟨st, u, t⟩ hPre =>
    m.refines_event e st u t (hInitial (st, u, t) hPre) hRegion hControl hFlow

end TimedModel

end CPSLib
