import CPSLib.Stdlib.Triggered
import CPSLib.Core.QODE

/-!
# Liveness and Deadlock-Freedom for Triggered Models

Separate opt-in liveness layer over `CPSLib.Stdlib.Triggered`:
- `PointEvolvable`: automatic zero-duration evolution instances for `ODE`, `timeDependentODE`,
  `QODE`, and `product`.
- `step` and `step_nonempty`: 1-step deadlock-freedom theorems for `EventModel`, `TimedModel`,
  `ParamEventModel`, and `ParamTimedModel`, directly leveraging `PosReal`, `EventRegions`,
  `total`, and `updateTotal`.
- `HasProgress`: opt-in positive-time (non-Zeno) progress predicates for `Plant`, `ParamPlant`,
  `EventModel`, `TimedModel`, `ParamEventModel`, and `ParamTimedModel`, together with
  `.toPlant` and `.step_positive_time`.
-/

namespace CPSLib

open CPSLib.Refinement

/-! ### Zero-duration evolution helpers -/

private theorem hasDerivWithinAt_Icc_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (f' : E) : HasDerivWithinAt f f' (Set.Icc (0 : ℝ) 0) 0 := by
  rw [Set.Icc_self, HasDerivWithinAt, nhdsWithin_singleton, hasDerivAtFilter_iff_isLittleO,
    Filter.pure_prod, Filter.map_pure, Asymptotics.isLittleO_pure]
  simp

/-- `IndexedDeriv` families that admit constant zero-duration trajectories on `[0, 0]`. -/
class PointIndexedDeriv (I F : Type) [IndexedDeriv I F] where
  zero_duration (indices : Set I) (st rhs : F) :
    IndexedDeriv.has_deriv indices (fun _ => st) rhs (Set.Icc (0 : ℝ) 0) 0

instance [NormedAddCommGroup E] [NormedSpace ℝ E] : PointIndexedDeriv I (I → E) where
  zero_duration _ st rhs := fun i _ => hasDerivWithinAt_Icc_zero (fun _ => st i) (rhs i)

instance [IndexedDeriv I F₁] [IndexedDeriv I F₂]
    [PointIndexedDeriv I F₁] [PointIndexedDeriv I F₂] :
    PointIndexedDeriv I (F₁ × F₂) where
  zero_duration indices st rhs :=
    ⟨PointIndexedDeriv.zero_duration indices st.1 rhs.1,
     PointIndexedDeriv.zero_duration indices st.2 rhs.2⟩

/-- `Evolvable` ODEs that admit constant zero-duration trajectories on `[0, 0]`.
Automatically instantiated for `ODE`, `timeDependentODE`, `QODE`, and `product`. -/
class PointEvolvable (D : Type) (S : outParam Type) [Evolvable D S] where
  zero_duration (ode : D) (st : S) :
    Evolvable.denotation ode (fun _ => st) (Set.Icc (0 : ℝ) 0)

instance [NormedAddCommGroup E] [NormedSpace ℝ E] : PointEvolvable (E → E) E where
  zero_duration ode st := fun t ht => by
    have h0 : t = 0 := le_antisymm ht.2 ht.1
    subst h0
    exact hasDerivWithinAt_Icc_zero (fun _ => st) (ode st)

instance [NormedAddCommGroup E] [NormedSpace ℝ E] : PointEvolvable (ℝ → E → E) E where
  zero_duration ode st := fun t ht => by
    have h0 : t = 0 := le_antisymm ht.2 ht.1
    subst h0
    exact hasDerivWithinAt_Icc_zero (fun _ => st) (ode 0 st)

instance [IndexedDeriv I F] [PointIndexedDeriv I F] :
    PointEvolvable (Set I × (F → F)) F where
  zero_duration qode st := fun t ht => by
    have h0 : t = 0 := le_antisymm ht.2 ht.1
    subst h0
    exact PointIndexedDeriv.zero_duration qode.1 st (qode.2 st)

instance {α β σ τ : Type} [Evolvable α σ] [Evolvable β τ]
    [PointEvolvable α σ] [PointEvolvable β τ] : PointEvolvable (α × β) (σ × τ) where
  zero_duration ode st :=
    ⟨PointEvolvable.zero_duration ode.1 st.1, PointEvolvable.zero_duration ode.2 st.2⟩

private theorem mem_evolve_zero {D S : Type} [Evolvable D S] [PointEvolvable D S]
    {ode : D} {dom : S × ℝ → Prop} {st : S} (hdom : dom (st, 0)) :
    (st, (0 : ℝ)) ∈ SetM.run (evolve (ode, timeODE) dom (st, 0)) := by
  have hEvol : IsEvolution (fun t : ℝ => (st, t)) (Evolvable.denotation (ode, timeODE)) dom
      (st, 0) 0 := by
    refine ⟨rfl, ?_, PointEvolvable.zero_duration ode st, ?_⟩
    · intro t ht
      have h0 : t = 0 := le_antisymm ht.2 ht.1
      subst h0
      exact hdom
    · intro t _
      exact (hasDerivAt_id t).hasDerivWithinAt
  exact SemanticODE.mem_evolveSemantic _ _ _ 0 (fun t => (st, t)) le_rfl hEvol

private theorem mem_evolve_pos {D S : Type} [Evolvable D S]
    {ode : D} {dom : S × ℝ → Prop} {st : S} {d : ℝ} {traj : ℝ → S}
    (hd : 0 ≤ d)
    (hEvol : IsEvolution traj (Evolvable.denotation ode)
      (fun s => ∀ t ∈ Set.Icc 0 d, dom (s, t)) st d) :
    (traj d, d) ∈ SetM.run (evolve (ode, timeODE) dom (st, 0)) := by
  have hPair : IsEvolution (fun t => (traj t, t)) (Evolvable.denotation (ode, timeODE)) dom
      (st, 0) d := by
    refine ⟨Prod.ext hEvol.1 rfl, ?_, hEvol.2.2, ?_⟩
    · intro t ht
      exact hEvol.2.1 t ht t ht
    · intro t _
      exact (hasDerivAt_id t).hasDerivWithinAt
  exact SemanticODE.mem_evolveSemantic _ _ _ d (fun t => (traj t, t)) hd hPair

/-! ### Stateless Plant and Models -/

/-- Opt-in controllable positive-time progress for a `Plant`: from every state in
`plant.domain`, there is a control `u` and a strictly positive duration `d > 0` admitting a
valid evolution staying in `plant.domain`. -/
def Plant.HasProgress {S C D : Type} [Evolvable D S] (plant : Plant S C D) : Prop :=
  ∀ st, plant.domain st →
    ∃ u : C, ∃ d : ℝ, 0 < d ∧ ∃ traj : ℝ → S,
      IsEvolution traj (Evolvable.denotation (plant.dynamics u)) plant.domain st d

namespace EventModel

variable {S C D : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant S C D}

/-- One control-and-evolution cycle of an `EventModel`. -/
def step (e : EventModel plant) (st : S) : SetM (S × C × ℝ) := do
  let u ← e.controller st
  let (st, t) ← evolve (ode := (plant.dynamics u, timeODE))
                       (domain := fun (st, _) => e.regions.eventRegion st ∧ plant.domain st)
                       (st, 0)
                <|>
                evolve (ode := (plant.dynamics u, timeODE))
                       (domain := fun (st, _) => e.regions.outsideRegion st ∧ plant.domain st)
                       (st, 0)
  return (st, u, t)

/-- 1-step deadlock freedom: `EventRegions.outside_covers` and `e.total` guarantee every cycle
from a state in `plant.domain` has at least one non-aborting execution. -/
theorem step_nonempty [PointEvolvable D S] (e : EventModel plant)
    (hb : e.bounds) {st : S} (hdom : plant.domain st) :
    (SetM.run (e.step st)).Nonempty := by
  obtain ⟨u, hu⟩ := e.total hb st hdom
  refine ⟨(st, u, 0), ?_⟩
  simp only [step, mem_run_bind, mem_run_orElse, mem_run_pure]
  refine ⟨u, hu, (st, 0), ?_, rfl⟩
  rcases e.regions.mem_event_or_outside st with hEv | hOut
  · exact Or.inl (mem_evolve_zero ⟨hEv, hdom⟩)
  · exact Or.inr (mem_evolve_zero ⟨hOut, hdom⟩)

/-- Opt-in positive-time closed-loop progress (non-Zeno liveness) for an `EventModel`. -/
def HasProgress (e : EventModel plant) : Prop :=
  e.bounds → ∀ st, plant.domain st →
    ∃ u ∈ SetM.run (e.controller st), ∃ d : ℝ, 0 < d ∧ ∃ traj : ℝ → S,
      IsEvolution traj (Evolvable.denotation (plant.dynamics u))
        (fun s => e.regions.eventRegion s ∧ plant.domain s) st d ∨
      IsEvolution traj (Evolvable.denotation (plant.dynamics u))
        (fun s => e.regions.outsideRegion s ∧ plant.domain s) st d

/-- Positive-time progress of an `EventModel` implies controllable progress of its `Plant`. -/
theorem HasProgress.toPlant {e : EventModel plant} (hp : e.HasProgress) (hb : e.bounds) :
    plant.HasProgress := by
  intro st hdom
  obtain ⟨u, _, d, hd, traj, hEv | hOut⟩ := hp hb st hdom
  · exact ⟨u, d, hd, traj, hEv.1, fun t ht => (hEv.2.1 t ht).2, hEv.2.2⟩
  · exact ⟨u, d, hd, traj, hOut.1, fun t ht => (hOut.2.1 t ht).2, hOut.2.2⟩

/-- Positive-time progress produces a step endpoint with strictly positive elapsed time. -/
theorem HasProgress.step_positive_time {e : EventModel plant} (hp : e.HasProgress)
    (hb : e.bounds) {st : S} (hdom : plant.domain st) :
    ∃ res ∈ SetM.run (e.step st), 0 < res.2.2 := by
  obtain ⟨u, hu, d, hd, traj, hEv | hOut⟩ := hp hb st hdom
  · refine ⟨(traj d, u, d), ?_, hd⟩
    simp only [step, mem_run_bind, mem_run_orElse, mem_run_pure]
    exact ⟨u, hu, (traj d, d), Or.inl (mem_evolve_pos hd.le
      ⟨hEv.1, fun t ht _ _ => hEv.2.1 t ht, hEv.2.2⟩), rfl⟩
  · refine ⟨(traj d, u, d), ?_, hd⟩
    simp only [step, mem_run_bind, mem_run_orElse, mem_run_pure]
    exact ⟨u, hu, (traj d, d), Or.inr (mem_evolve_pos hd.le
      ⟨hOut.1, fun t ht _ _ => hOut.2.1 t ht, hOut.2.2⟩), rfl⟩

end EventModel

namespace TimedModel

variable {S C D : Type} [Evolvable D S] {plant : Plant S C D}

/-- One control-and-evolution cycle of a `TimedModel`. -/
def step (m : TimedModel plant) (st : S) : SetM (S × C × ℝ) := do
  let u ← m.controller m.maxDelay st
  let (st, t) ← evolve (ode := (plant.dynamics u, timeODE))
                       (domain := fun (st, t) => t ≤ m.maxDelay ∧ plant.domain st)
                       (st, 0)
  return (st, u, t)

/-- 1-step deadlock freedom: `PosReal` (`0 < maxDelay`) and `m.total` guarantee every cycle
from a state in `plant.domain` has at least one non-aborting execution. -/
theorem step_nonempty [PointEvolvable D S] (m : TimedModel plant)
    (hb : m.bounds) {st : S} (hdom : plant.domain st) :
    (SetM.run (m.step st)).Nonempty := by
  obtain ⟨u, hu⟩ := m.total hb st hdom
  refine ⟨(st, u, 0), ?_⟩
  simp only [step, mem_run_bind, mem_run_pure]
  exact ⟨u, hu, (st, 0), mem_evolve_zero ⟨m.maxDelay.2.le, hdom⟩, rfl⟩

/-- Opt-in positive-time closed-loop progress (non-Zeno liveness) for a `TimedModel`. -/
def HasProgress (m : TimedModel plant) : Prop :=
  m.bounds → ∀ st, plant.domain st →
    ∃ u ∈ SetM.run (m.controller m.maxDelay st), ∃ d : ℝ, 0 < d ∧ d ≤ m.maxDelay ∧
      ∃ traj : ℝ → S,
        IsEvolution traj (Evolvable.denotation (plant.dynamics u)) plant.domain st d

/-- Positive-time progress of a `TimedModel` implies controllable progress of its `Plant`. -/
theorem HasProgress.toPlant {m : TimedModel plant} (hp : m.HasProgress) (hb : m.bounds) :
    plant.HasProgress := by
  intro st hdom
  obtain ⟨u, _, d, hd, _, traj, hEvol⟩ := hp hb st hdom
  exact ⟨u, d, hd, traj, hEvol⟩

/-- Positive-time progress produces a step endpoint with strictly positive elapsed time. -/
theorem HasProgress.step_positive_time {m : TimedModel plant} (hp : m.HasProgress)
    (hb : m.bounds) {st : S} (hdom : plant.domain st) :
    ∃ res ∈ SetM.run (m.step st), 0 < res.2.2 := by
  obtain ⟨u, hu, d, hd, hdMax, traj, hEvol⟩ := hp hb st hdom
  refine ⟨(traj d, u, d), ?_, hd⟩
  simp only [step, mem_run_bind, mem_run_pure]
  refine ⟨u, hu, (traj d, d), mem_evolve_pos hd.le ?_, rfl⟩
  exact ⟨hEvol.1, fun t ht t' ht' => ⟨ht'.2.trans hdMax, hEvol.2.1 t ht⟩, hEvol.2.2⟩

end TimedModel

/-! ### Parameterized Plant and Models -/

/-- Opt-in controllable positive-time progress for a `ParamPlant`. -/
def ParamPlant.HasProgress {K S C D : Type} [Evolvable D S] (plant : ParamPlant K S C D) : Prop :=
  ∀ k st, plant.domain k st →
    ∃ u : C, ∃ d : ℝ, 0 < d ∧ ∃ traj : ℝ → S,
      IsEvolution traj (Evolvable.denotation (plant.dynamics k u)) (plant.domain k) st d

namespace ParamEventModel

variable {K S C D : Type} [TopologicalSpace S] [Evolvable D S] {plant : ParamPlant K S C D}

/-- One update, control, and evolution cycle of a `ParamEventModel`. -/
def step (e : ParamEventModel plant) (k : K) (st : S) : SetM (K × S × C × ℝ) := do
  let k ← e.update k st
  let u ← e.controller k st
  let (st, t) ← evolve (ode := (plant.dynamics k u, timeODE))
                       (domain := fun (st, _) => (e.regions k).eventRegion st ∧ plant.domain k st)
                       (st, 0)
                <|>
                evolve (ode := (plant.dynamics k u, timeODE))
                       (domain := fun (st, _) =>
                         (e.regions k).outsideRegion st ∧ plant.domain k st)
                       (st, 0)
  return (k, st, u, t)

/-- 1-step deadlock freedom: `e.updateTotal`, `e.total`, and `EventRegions.outside_covers`
guarantee every cycle from a state in `plant.domain k` has a non-aborting execution. -/
theorem step_nonempty [PointEvolvable D S] (e : ParamEventModel plant)
    (hb : e.bounds) {k : K} {st : S} (hdom : plant.domain k st) :
    (SetM.run (e.step k st)).Nonempty := by
  obtain ⟨k', hk', hdom'⟩ := e.updateTotal hb k st hdom
  obtain ⟨u, hu⟩ := e.total hb k' st hdom'
  refine ⟨(k', st, u, 0), ?_⟩
  simp only [step, mem_run_bind, mem_run_orElse, mem_run_pure]
  refine ⟨k', hk', u, hu, (st, 0), ?_, rfl⟩
  rcases (e.regions k').mem_event_or_outside st with hEv | hOut
  · exact Or.inl (mem_evolve_zero ⟨hEv, hdom'⟩)
  · exact Or.inr (mem_evolve_zero ⟨hOut, hdom'⟩)

/-- Opt-in positive-time closed-loop progress (non-Zeno liveness) for a `ParamEventModel`. -/
def HasProgress (e : ParamEventModel plant) : Prop :=
  e.bounds → ∀ k st, plant.domain k st →
    ∃ k' ∈ SetM.run (e.update k st), ∃ u ∈ SetM.run (e.controller k' st),
      ∃ d : ℝ, 0 < d ∧ ∃ traj : ℝ → S,
        IsEvolution traj (Evolvable.denotation (plant.dynamics k' u))
          (fun s => (e.regions k').eventRegion s ∧ plant.domain k' s) st d ∨
        IsEvolution traj (Evolvable.denotation (plant.dynamics k' u))
          (fun s => (e.regions k').outsideRegion s ∧ plant.domain k' s) st d

/-- Positive-time progress produces a step endpoint with strictly positive elapsed time. -/
theorem HasProgress.step_positive_time {e : ParamEventModel plant} (hp : e.HasProgress)
    (hb : e.bounds) {k : K} {st : S} (hdom : plant.domain k st) :
    ∃ res ∈ SetM.run (e.step k st), 0 < res.2.2.2 := by
  obtain ⟨k', hk', u, hu, d, hd, traj, hEv | hOut⟩ := hp hb k st hdom
  · refine ⟨(k', traj d, u, d), ?_, hd⟩
    simp only [step, mem_run_bind, mem_run_orElse, mem_run_pure]
    exact ⟨k', hk', u, hu, (traj d, d), Or.inl (mem_evolve_pos hd.le
      ⟨hEv.1, fun t ht _ _ => hEv.2.1 t ht, hEv.2.2⟩), rfl⟩
  · refine ⟨(k', traj d, u, d), ?_, hd⟩
    simp only [step, mem_run_bind, mem_run_orElse, mem_run_pure]
    exact ⟨k', hk', u, hu, (traj d, d), Or.inr (mem_evolve_pos hd.le
      ⟨hOut.1, fun t ht _ _ => hOut.2.1 t ht, hOut.2.2⟩), rfl⟩

end ParamEventModel

namespace ParamTimedModel

variable {K S C D : Type} [Evolvable D S] {plant : ParamPlant K S C D}

/-- One update, control, and bounded-evolution cycle of a `ParamTimedModel`. -/
def step (m : ParamTimedModel plant) (k : K) (st : S) : SetM (K × S × C × ℝ) := do
  let k ← m.update k st
  let u ← m.controller m.maxDelay k st
  let (st, t) ← evolve (ode := (plant.dynamics k u, timeODE))
                       (domain := fun (st, t) => t ≤ m.maxDelay ∧ plant.domain k st)
                       (st, 0)
  return (k, st, u, t)

/-- 1-step deadlock freedom: `m.updateTotal`, `m.total`, and `PosReal` guarantee every cycle
from a state in `plant.domain k` has a non-aborting execution. -/
theorem step_nonempty [PointEvolvable D S] (m : ParamTimedModel plant)
    (hb : m.bounds) {k : K} {st : S} (hdom : plant.domain k st) :
    (SetM.run (m.step k st)).Nonempty := by
  obtain ⟨k', hk', hdom'⟩ := m.updateTotal hb k st hdom
  obtain ⟨u, hu⟩ := m.total hb k' st hdom'
  refine ⟨(k', st, u, 0), ?_⟩
  simp only [step, mem_run_bind, mem_run_pure]
  exact ⟨k', hk', u, hu, (st, 0), mem_evolve_zero ⟨m.maxDelay.2.le, hdom'⟩, rfl⟩

/-- Opt-in positive-time closed-loop progress (non-Zeno liveness) for a `ParamTimedModel`. -/
def HasProgress (m : ParamTimedModel plant) : Prop :=
  m.bounds → ∀ k st, plant.domain k st →
    ∃ k' ∈ SetM.run (m.update k st), ∃ u ∈ SetM.run (m.controller m.maxDelay k' st),
      ∃ d : ℝ, 0 < d ∧ d ≤ m.maxDelay ∧ ∃ traj : ℝ → S,
        IsEvolution traj (Evolvable.denotation (plant.dynamics k' u)) (plant.domain k') st d

/-- Positive-time progress produces a step endpoint with strictly positive elapsed time. -/
theorem HasProgress.step_positive_time {m : ParamTimedModel plant} (hp : m.HasProgress)
    (hb : m.bounds) {k : K} {st : S} (hdom : plant.domain k st) :
    ∃ res ∈ SetM.run (m.step k st), 0 < res.2.2.2 := by
  obtain ⟨k', hk', u, hu, d, hd, hdMax, traj, hEvol⟩ := hp hb k st hdom
  refine ⟨(k', traj d, u, d), ?_, hd⟩
  simp only [step, mem_run_bind, mem_run_pure]
  refine ⟨k', hk', u, hu, (traj d, d), mem_evolve_pos hd.le ?_, rfl⟩
  exact ⟨hEvol.1, fun t ht t' ht' => ⟨ht'.2.trans hdMax, hEvol.2.1 t ht⟩, hEvol.2.2⟩

end ParamTimedModel

end CPSLib
