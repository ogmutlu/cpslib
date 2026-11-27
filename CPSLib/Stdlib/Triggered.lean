import CPSLib.Stdlib.Refinement
import CPSLib.Tactic.EventRegion

/-!
# Event- and Time-triggered API

An API for modeling event-triggered and time-triggered hybrid programs from a shared physical
`Plant` (or `ParamPlant` when a discrete mode/population state `K` is updated between cycles
and held constant during continuous evolution), written in readable imperative `do` notation.

Invariants enforced by construction:
- `PosReal` ensures time-triggered delay bounds are strictly positive (`0 < ε`), preventing
  vacuous abortion (`ε < 0`) and frozen time (`ε = 0`).
- `EventRegions` requires `eventRegion` to be closed (`closed_event`) and `outsideRegion`
  to cover its topological closed complement (`outside_covers`), preventing boundary-blocking
  vacuity. Both proof obligations are discharged automatically for standard algebraic
  predicates by `event_closed` and `event_outside_covers`.
- `EventModel` / `TimedModel` (for `Plant S C D`) and `ParamEventModel` / `ParamTimedModel`
  (for `ParamPlant K S C D`) bundle the controller, regions/delay, and totality certificates
  (`total` and `updateTotal`, discharged automatically under `bounds` by `controller_total`
  and `update_total`), exposing a transparent `.program` method.
- `controller_refines` discharges controller inclusion automatically during refinement, and
  `staysIn_pos_of_reserve` / `staysIn_nonneg_of_reserve` streamline countdown-margin flow proofs.

See `CPSLib.Stdlib.TriggeredLiveness` for 1-step deadlock-freedom (`step_nonempty`) and
opt-in positive-time progress (`HasProgress`).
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
`controller`, and totality proof `total` (discharged automatically under `bounds` by
`controller_total`). -/
structure EventModel {S C D : Type} [TopologicalSpace S] (plant : Plant S C D) where
  regions : EventRegions S
  controller : S → SetM C
  bounds : Prop := True
  total : bounds → ∀ st, plant.domain st → (SetM.run (controller st)).Nonempty := by
    controller_total

/-- A time-triggered hybrid model over `plant`, supplying the same strictly positive `maxDelay`
to the controller and the continuous phase, together with a totality proof `total`. -/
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
  have h := timedLoop_refines_eventLoop
    (timeController := m.controller m.maxDelay) (eventController := e.controller)
    (ode := plant.dynamics) (domain := plant.domain)
    (eventRegion := e.regions.eventRegion) (complementRegion := e.regions.outsideRegion)
    (invariant := invariant) (ε := m.maxDelay)
    st u t hInitial hRegion hControl hFlow
  simpa only [TimedModel.program, EventModel.program, inLoop, timedFlow, eventFlow,
    bind_assoc, Prod.mk.eta, bind_pure, pure_bind] using h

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

/-! ### Parameterized Plants (Discrete Mode / Population State `K`) -/

/-- A physical plant parameterized by a discrete state `K` (e.g. active car sets or lanes)
that stays constant during continuous evolution while the continuous state `S` evolves. -/
structure ParamPlant (K S C D : Type) where
  dynamics : K → C → D
  domain : K → S → Prop

/-- `plant.StaysIn region maxDelay k st u` holds when every endpoint of a bounded evolution
from `st` with discrete parameter `k` and fixed control `u` lies in `region`. -/
def ParamPlant.StaysIn {K S C D : Type} [Evolvable D S] (plant : ParamPlant K S C D)
    (region : S → Prop) (maxDelay : PosReal) (k : K) (st : S) (u : C) : Prop :=
  TimedFlowStaysInEventRegion (plant.dynamics k u) (plant.domain k) region maxDelay st

/-- Countdown-margin flow helper for `ParamPlant` (strict inequality). -/
theorem ParamPlant.staysIn_pos_of_reserve {K S C D : Type} [Evolvable D S]
    (plant : ParamPlant K S C D) (maxDelay : PosReal) {k : K} {st : S} {u : C}
    (margin : S → ℝ) (reserve deriv : S × ℝ → ℝ)
    (hPrime : HasPrime (Evolvable.denotation (plant.dynamics k u, timeODE))
      (fun (s, t) => t ≤ (maxDelay : ℝ) ∧ plant.domain k s)
      (fun (s, t) => margin s - reserve (s, t)) deriv)
    (hInit : reserve (st, 0) < margin st)
    (hDeriv : ∀ s (t : ℝ), t ≤ (maxDelay : ℝ) → plant.domain k s → 0 ≤ deriv (s, t))
    (hReserve : ∀ s (t : ℝ), t ≤ (maxDelay : ℝ) → plant.domain k s → 0 ≤ reserve (s, t)) :
    plant.StaysIn (fun s => 0 < margin s) maxDelay k st u :=
  Plant.staysIn_pos_of_reserve ⟨plant.dynamics k, plant.domain k⟩ maxDelay margin reserve deriv
    hPrime hInit hDeriv hReserve

/-- Countdown-margin flow helper for `ParamPlant` (non-strict inequality). -/
theorem ParamPlant.staysIn_nonneg_of_reserve {K S C D : Type} [Evolvable D S]
    (plant : ParamPlant K S C D) (maxDelay : PosReal) {k : K} {st : S} {u : C}
    (margin : S → ℝ) (reserve deriv : S × ℝ → ℝ)
    (hPrime : HasPrime (Evolvable.denotation (plant.dynamics k u, timeODE))
      (fun (s, t) => t ≤ (maxDelay : ℝ) ∧ plant.domain k s)
      (fun (s, t) => margin s - reserve (s, t)) deriv)
    (hInit : reserve (st, 0) ≤ margin st)
    (hDeriv : ∀ s (t : ℝ), t ≤ (maxDelay : ℝ) → plant.domain k s → 0 ≤ deriv (s, t))
    (hReserve : ∀ s (t : ℝ), t ≤ (maxDelay : ℝ) → plant.domain k s → 0 ≤ reserve (s, t)) :
    plant.StaysIn (fun s => 0 ≤ margin s) maxDelay k st u :=
  Plant.staysIn_nonneg_of_reserve ⟨plant.dynamics k, plant.domain k⟩ maxDelay margin reserve deriv
    hPrime hInit hDeriv hReserve

/-- An event-triggered hybrid model over a `ParamPlant`, updating the discrete parameter `K`
via `update` before each control choice and continuous evolution of `S`.
Both `updateTotal` and `total` are enforced under `bounds` to prevent vacuous deadlock. -/
structure ParamEventModel {K S C D : Type} [TopologicalSpace S] (plant : ParamPlant K S C D) where
  regions : K → EventRegions S
  update : K → S → SetM K := fun k _ => pure k
  controller : K → S → SetM C
  bounds : Prop := True
  updateTotal : bounds → ∀ k st, plant.domain k st →
      ∃ k' ∈ SetM.run (update k st), plant.domain k' st := by
    update_total
  total : bounds → ∀ k st, plant.domain k st → (SetM.run (controller k st)).Nonempty := by
    controller_total

/-- A time-triggered hybrid model over a `ParamPlant`, updating the discrete parameter `K`
via `update` before each control choice and bounded continuous evolution of `S`.
Both `updateTotal` and `total` are enforced under `bounds` to prevent vacuous deadlock. -/
structure ParamTimedModel {K S C D : Type} (plant : ParamPlant K S C D) where
  maxDelay : PosReal
  update : K → S → SetM K := fun k _ => pure k
  controller : PosReal → K → S → SetM C
  bounds : Prop := True
  updateTotal : bounds → ∀ k st, plant.domain k st →
      ∃ k' ∈ SetM.run (update k st), plant.domain k' st := by
    update_total
  total : bounds → ∀ k st, plant.domain k st →
      (SetM.run (controller maxDelay k st)).Nonempty := by
    controller_total

namespace ParamEventModel

variable {K S C D : Type} [Inhabited C] [TopologicalSpace S] [Evolvable D S]
  {plant : ParamPlant K S C D}

/-- Transparent imperative event-triggered hybrid program over `(K × S × C × ℝ)`. -/
def program (e : ParamEventModel plant)
    (k : K) (st : S) (u : C := default) (t : ℝ := 0) : SetM (K × S × C × ℝ) := do
  let mut (k, st, u, t) := (k, st, u, t)
  let n ← choose ℕ
  for _ in [:n] do
    k ← e.update k st
    u ← e.controller k st
    (st, t) ← evolve (ode := (plant.dynamics k u, timeODE))
                     (domain := fun (st, _) => (e.regions k).eventRegion st ∧ plant.domain k st)
                     (st, 0)
              <|>
              evolve (ode := (plant.dynamics k u, timeODE))
                     (domain := fun (st, _) => (e.regions k).outsideRegion st ∧ plant.domain k st)
                     (st, 0)
  return (k, st, u, t)

end ParamEventModel

namespace ParamTimedModel

variable {K S C D : Type} [Inhabited C] [Evolvable D S] {plant : ParamPlant K S C D}

/-- Transparent imperative time-triggered hybrid program over `(K × S × C × ℝ)`. -/
def program (m : ParamTimedModel plant)
    (k : K) (st : S) (u : C := default) (t : ℝ := 0) : SetM (K × S × C × ℝ) := do
  let mut (k, st, u, t) := (k, st, u, t)
  let n ← choose ℕ
  for _ in [:n] do
    k ← m.update k st
    u ← m.controller m.maxDelay k st
    (st, t) ← evolve (ode := (plant.dynamics k u, timeODE))
                     (domain := fun (st, t) => t ≤ m.maxDelay ∧ plant.domain k st)
                     (st, 0)
  return (k, st, u, t)

/-- Time-triggered refinement of event-triggered control on the same `ParamPlant`. -/
theorem refines_event [TopologicalSpace S]
    (m : ParamTimedModel plant) (e : ParamEventModel plant)
    {invariant : K → S → Prop}
    (k : K) (st : S) (u : C := default) (t : ℝ := 0) (hInitial : invariant k st)
    (hRegion : ∀ k st, invariant k st → (e.regions k).eventRegion st)
    (hUpdate : ∀ k st, invariant k st →
      SetM.run (m.update k st) ⊆ SetM.run (e.update k st) := by controller_refines)
    (hUpdateInv : ∀ k st, invariant k st →
      ∀ k' ∈ SetM.run (m.update k st), invariant k' st := by
        intro _ _ h _ h'; exact (Set.mem_singleton_iff.mp h') ▸ h)
    (hControl : ∀ k st, plant.domain k st → invariant k st →
      SetM.run (m.controller m.maxDelay k st) ⊆ SetM.run (e.controller k st) := by
        controller_refines)
    (hFlow : ∀ k st u, plant.domain k st → invariant k st →
      u ∈ SetM.run (m.controller m.maxDelay k st) →
      plant.StaysIn (invariant k) m.maxDelay k st u) :
    SetM.run (m.program k st u t) ⊆ SetM.run (e.program k st u t) := by
  let stepT (s : K × S × C × ℝ) : SetM (K × S × C × ℝ) := do
    let k₁ ← m.update s.1 s.2.1
    let u' ← m.controller m.maxDelay k₁ s.2.1
    let res ← timedFlow (plant.dynamics k₁) (plant.domain k₁) m.maxDelay s.2.1 u'
    return (k₁, res.1, u', res.2)
  let stepE (s : K × S × C × ℝ) : SetM (K × S × C × ℝ) := do
    let k₁ ← e.update s.1 s.2.1
    let u' ← e.controller k₁ s.2.1
    let res ← eventFlow (plant.dynamics k₁) (plant.domain k₁) (e.regions k₁).eventRegion
      (e.regions k₁).outsideRegion s.2.1 u'
    return (k₁, res.1, u', res.2)
  have hIter : ∀ n : ℕ, ∀ s ∈ SetM.run (ForIn.forIn [:n] (k, st, u, t) (fun _ s => do
        let s' ← stepT s
        return ForInStep.yield s')),
      s ∈ SetM.run (ForIn.forIn [:n] (k, st, u, t) (fun _ s => do
        let s' ← stepE s
        return ForInStep.yield s')) ∧ invariant s.1 s.2.1 := by
    intro n
    induction n with
    | zero =>
      intro s hs
      rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hs ⊢
      rw [Set.mem_singleton_iff.mp hs]
      exact ⟨Set.mem_singleton (k, st, u, t), hInitial⟩
    | succ n ih =>
      intro s' hs'
      rw [forIn_range_succ] at hs' ⊢
      rw [mem_run_bind] at hs' ⊢
      obtain ⟨mid, hMid, hMidStep⟩ := hs'
      obtain ⟨hMidE, hMidInv⟩ := ih mid hMid
      simp only [stepT, mem_run_bind, mem_run_pure] at hMidStep
      obtain ⟨k₁, hUpd, a', hChoice, ⟨sEnd, tEnd⟩, hTimed, rfl⟩ := hMidStep
      have hInv₁ : invariant k₁ mid.2.1 := hUpdateInv mid.1 mid.2.1 hMidInv k₁ hUpd
      have hEvol := hTimed
      simp only [timedFlow, Prod.mk.eta, bind_pure] at hEvol
      have hDom : plant.domain k₁ mid.2.1 :=
        (SemanticODE.evolveSemantic_domain_at_start
          (Evolvable.denotation (plant.dynamics k₁ a', timeODE)) _ hEvol).2
      have hPres := hFlow k₁ mid.2.1 a' hDom hInv₁ hChoice
      have hCut : TimedFlowStaysInEventRegion (plant.dynamics k₁ a') (plant.domain k₁)
          (e.regions k₁).eventRegion m.maxDelay mid.2.1 :=
        fun init hInit fin hFin => hRegion k₁ fin.1 (hPres init hInit fin hFin)
      have hEvent := dynTime_refines_dynEv_at
        (complementRegion := (e.regions k₁).outsideRegion) hCut hTimed
      refine ⟨⟨mid, hMidE, ?_⟩, hPres (mid.2.1, 0) ⟨rfl, rfl⟩ (sEnd, tEnd) hEvol⟩
      simp only [stepE, mem_run_bind, mem_run_pure]
      exact ⟨k₁, hUpdate mid.1 mid.2.1 hMidInv hUpd, a', hControl k₁ mid.2.1 hDom hInv₁ hChoice,
        (sEnd, tEnd), hEvent, rfl⟩
  intro result hRun
  have hRun' : result ∈ SetM.run (do
      let n ← choose ℕ
      ForIn.forIn [:n] (k, st, u, t) (fun _ s => do
        let s' ← stepT s
        return ForInStep.yield s')) := by
    simpa only [ParamTimedModel.program, stepT, timedFlow, bind_assoc, Prod.mk.eta, bind_pure,
      pure_bind] using hRun
  simp only [mem_run_bind, mem_run_choose, true_and] at hRun'
  obtain ⟨n, hn⟩ := hRun'
  suffices hGoal : result ∈ SetM.run (do
      let n' ← choose ℕ
      ForIn.forIn [:n'] (k, st, u, t) (fun _ s => do
        let s' ← stepE s
        return ForInStep.yield s')) by
    simpa only [ParamEventModel.program, stepE, eventFlow, bind_assoc, Prod.mk.eta, bind_pure,
      pure_bind] using hGoal
  simp only [mem_run_bind, mem_run_choose, true_and]
  exact ⟨n, (hIter n result hn).1⟩

/-- Transfer any safety postcondition proved for a `ParamEventModel` to a `ParamTimedModel`. -/
theorem ensures_of_event [TopologicalSpace S]
    (m : ParamTimedModel plant) (e : ParamEventModel plant)
    {invariant : K → S → Prop} {pre post : K × S × C × ℝ → Prop}
    (hEvent : Ensures (fun k st u t => e.program k st u t) pre post)
    (hInitial : ∀ s, pre s → invariant s.1 s.2.1)
    (hRegion : ∀ k st, invariant k st → (e.regions k).eventRegion st)
    (hUpdate : ∀ k st, invariant k st →
      SetM.run (m.update k st) ⊆ SetM.run (e.update k st) := by controller_refines)
    (hUpdateInv : ∀ k st, invariant k st →
      ∀ k' ∈ SetM.run (m.update k st), invariant k' st := by
        intro _ _ h _ h'; exact (Set.mem_singleton_iff.mp h') ▸ h)
    (hControl : ∀ k st, plant.domain k st → invariant k st →
      SetM.run (m.controller m.maxDelay k st) ⊆ SetM.run (e.controller k st) := by
        controller_refines)
    (hFlow : ∀ k st u, plant.domain k st → invariant k st →
      u ∈ SetM.run (m.controller m.maxDelay k st) →
      plant.StaysIn (invariant k) m.maxDelay k st u) :
    Ensures (fun k st u t => m.program k st u t) pre post :=
  Ensures.of_refines hEvent fun ⟨k, st, u, t⟩ hPre =>
    m.refines_event e k st u t (hInitial (k, st, u, t) hPre) hRegion hUpdate hUpdateInv
      hControl hFlow

end ParamTimedModel

end CPSLib
