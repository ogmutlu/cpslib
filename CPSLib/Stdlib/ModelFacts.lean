import CPSLib.Stdlib.Models
import CPSLib.Stdlib.Helpers
import CPSLib.Core.QODE
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Hybrid models: theorems

The definitions are in `CPSLib.Stdlib.Models`. This file proves what models need about them.
Once for every model
kind (`HybridModel`): the program is the loop of cycles (`program_eq`), the loop rule,
divergence from a uniform gain, the first way to prove `Verified`, and what `MonitorNeeded`
means. For each kind: the generic theorem of its safety argument, proof rules for progress, and
the second way to prove `Verified`. Then the refinement of event-triggered models by
time-triggered ones, the reserve lemmas, the controller combinators, and the closed-form solution
of constant acceleration.
-/

namespace CPSLib

/-- The environment always has a move. -/
theorem ControlLoop.environment_total {K S C : Type} (loop : ControlLoop K S C) (k : K) (s : S) :
    (SetM.run (loop.environment k s)).Nonempty :=
  ⟨k, loop.environment_stays k s⟩

/-! ## Hybrid models

Everything here holds for every model kind. The proofs work on `iterate`, which takes one `step`
per cycle; `program_eq` connects it to the program once. -/

namespace HybridModel

variable {K S C D : Type} {plant : Plant K S C D}

private theorem iterate_eq (h : HybridModel plant) (x : Config K C S) :
    h.iterate x = (do
      let n ← choose ℕ
      ForIn.forIn [:n] x (fun _ s => do
        let s' ← h.step s
        return ForInStep.yield s')) := by
  unfold iterate
  simp only [bind_pure]

/-- The loop of cycles with the configuration kept as a tuple, which is how the program's `do`
block with `let mut (k, c, s, t)` stores it. -/
private theorem iterate_eq_tuple (h : HybridModel plant) (x : Config K C S) :
    h.iterate x = (do
      let n ← choose ℕ
      let r ← ForIn.forIn [:n] (x.mode, x.command, x.state, x.time) (fun _ r => do
        let k ← h.environment r.1 r.2.2.1
        let c ← h.controller k r.2.1 r.2.2.1 r.2.2.2
        let (s, d) ← h.flow k c (h.reset k c r.2.2.1)
        return ForInStep.yield (k, c, s, r.2.2.2 + d))
      return ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩) := by
  have hMap := map_forIn_range
    (fun r : K × C × S × ℝ => (⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩ : Config K C S))
    (fun r => do
      let k ← h.environment r.1 r.2.2.1
      let c ← h.controller k r.2.1 r.2.2.1 r.2.2.2
      let (s, d) ← h.flow k c (h.reset k c r.2.2.1)
      return (k, c, s, r.2.2.2 + d))
    h.step (fun r => by simp [step])
  rw [iterate_eq]
  congr 1
  funext n
  have h' := hMap n (x.mode, x.command, x.state, x.time)
  rw [map_eq_bind_pure_comp] at h'
  simp only [bind_assoc, pure_bind] at h'
  exact h'.symm

/-- The program is the loop of cycles. -/
theorem program_eq (h : HybridModel plant) (x : Config K C S) : h.program x = h.iterate x := by
  rw [iterate_eq_tuple]
  simp only [program]

private theorem mem_iterate_iff (h : HybridModel plant) (x y : Config K C S) :
    y ∈ SetM.run (h.iterate x) ↔
      ∃ n : ℕ, y ∈ SetM.run (ForIn.forIn [:n] x (fun _ s => do
        let s' ← h.step s
        return ForInStep.yield s')) := by
  rw [iterate_eq]
  simp only [mem_run_bind, mem_run_choose, true_and]

/-- One more cycle. -/
theorem mem_program_step (h : HybridModel plant) {x y z : Config K C S}
    (hy : y ∈ SetM.run (h.program x)) (hz : z ∈ SetM.run (h.step y)) :
    z ∈ SetM.run (h.program x) := by
  rw [program_eq, mem_iterate_iff] at hy ⊢
  obtain ⟨n, hn⟩ := hy
  refine ⟨n + 1, ?_⟩
  rw [forIn_range_succ, mem_run_bind]
  exact ⟨y, hn, hz⟩

/-- The loop rule, once for every model: a predicate kept by one cycle is kept by the program. -/
theorem program_invariant (h : HybridModel plant) (inv : Config K C S → Prop)
    (hStep : ∀ x, inv x → ∀ y ∈ SetM.run (h.step x), inv y)
    (x : Config K C S) (hx : inv x) :
    ∀ y ∈ SetM.run (h.program x), inv y := by
  intro y hy
  rw [program_eq, mem_iterate_iff] at hy
  obtain ⟨n, hn⟩ := hy
  induction n generalizing y with
  | zero =>
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hn
    rw [Set.mem_singleton_iff.mp hn]
    exact hx
  | succ n ih =>
    rw [forIn_range_succ, mem_run_bind] at hn
    obtain ⟨mid, hMid, hStepMem⟩ := hn
    exact hStep mid (ih mid hMid) y hStepMem

/-- Runs compose: a run continued from one of its results is a run. -/
theorem mem_program_trans (h : HybridModel plant) {x y z : Config K C S}
    (hy : y ∈ SetM.run (h.program x)) (hz : z ∈ SetM.run (h.program y)) :
    z ∈ SetM.run (h.program x) :=
  h.program_invariant (fun w => w ∈ SetM.run (h.program x))
    (fun _ hw _ hv => h.mem_program_step hw hv) y hy z hz

/-- Another controller adds no runs if, on every configuration the model reaches, it makes only
decisions the model's controller makes too. -/
theorem program_subset_of_controller (h : HybridModel plant) (controller : Controller K S C)
    (controller_total : ∀ k c s t, (SetM.run (controller k c s t)).Nonempty) (x : Config K C S)
    (hSub : ∀ y ∈ SetM.run (h.program x), ∀ k ∈ SetM.run (h.environment y.mode y.state),
      SetM.run (controller k y.command y.state y.time) ⊆
        SetM.run (h.controller k y.command y.state y.time)) :
    SetM.run (HybridModel.program ({ h with controller, controller_total } : HybridModel plant) x) ⊆
      SetM.run (h.program x) := by
  refine HybridModel.program_invariant ({ h with controller, controller_total } : HybridModel plant)
    (· ∈ SetM.run (h.program x)) (fun y hy z hz => h.mem_program_step hy ?_) x
    (h.mem_program_self x)
  simp only [step, mem_run_bind] at hz ⊢
  obtain ⟨k, hk, c, hc, rest⟩ := hz
  exact ⟨k, hk, c, hSub y hy k hk hc, rest⟩

/-- Divergence from a uniform gain: if every cycle ends in the domain and from every state of
the domain some run gains at least `δ > 0`, runs reach every time. The gain may take several
cycles, so single cycles may be arbitrarily short. -/
theorem diverges_of_uniform (h : HybridModel plant)
    (hKeep : ∀ x : Config K C S, ∀ y ∈ SetM.run (h.step x), plant.domain y.mode y.state)
    {δ : ℝ} (hδ : 0 < δ)
    (hGain : ∀ x : Config K C S, plant.domain x.mode x.state →
      ∃ y ∈ SetM.run (h.program x), x.time + δ ≤ y.time) :
    ∀ x, plant.domain x.mode x.state → h.Diverges x := by
  have hMany : ∀ n : ℕ, ∀ x : Config K C S, plant.domain x.mode x.state →
      ∃ y ∈ SetM.run (h.program x), x.time + n * δ ≤ y.time := by
    intro n
    induction n with
    | zero => exact fun x _ => ⟨x, h.mem_program_self x, by simp⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hGain x hx
      obtain ⟨z, hz, hyz⟩ := ih y (h.program_invariant
        (fun w => plant.domain w.mode w.state) (fun w _ => hKeep w) x hx y hy)
      refine ⟨z, h.mem_program_trans hy hz, ?_⟩
      push_cast
      linarith
  intro x hx T
  obtain ⟨n, hn⟩ := exists_nat_ge (T / δ)
  obtain ⟨y, hy, hxy⟩ := hMany n x hx
  have hT : T ≤ n * δ := (div_le_iff₀ hδ).mp hn
  exact ⟨y, hy, by linarith⟩

/-- The first way to `Verified`: safety and readiness, proved by any method, and divergence on
the domain. `hZero` is what each model kind contributes: where decisions can start, some cycle
takes no time and ends in the domain. -/
theorem verified_of_diverges (h : HybridModel plant)
    (hZero : ∀ x, h.Ready x →
      ∃ y ∈ SetM.run (h.step x), y.time = x.time ∧ plant.domain y.mode y.state)
    {pre post : Config K C S → Prop}
    (hSafe : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), post y)
    (hReady : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), h.Ready y)
    (hDiv : ∀ x, plant.domain x.mode x.state → h.Diverges x) (hPreSat : ∃ x, pre x)
    (hPostFals : ∃ x, ¬ post x) : h.Verified pre post := by
  refine { safe := hSafe, ready := hReady, diverges := fun x hx y hy T => ?_,
           pre_satisfiable := hPreSat, post_falsifiable := hPostFals }
  obtain ⟨z, hz, hTime, hDom⟩ := hZero y (hReady x hx y hy)
  obtain ⟨w, hw, hTimeW⟩ := hDiv z hDom T
  refine ⟨w, h.mem_program_trans (h.mem_program_step (h.mem_program_self y) hz) hw, ?_⟩
  rw [← hTime]
  exact hTimeW

/-- What `MonitorNeeded` means, given safety of the model: some run from `pre` reaches a
configuration where the controller without its monitor makes a decision the model's controller
does not. So the violation is not caused by the plant alone. -/
theorem MonitorNeeded.forbidden_decision {h : HybridModel plant} {unmonitored : Controller K S C}
    {pre post : Config K C S → Prop} (hm : h.MonitorNeeded unmonitored pre post)
    (hSafe : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), post y) :
    ∃ x, pre x ∧ ∃ y ∈ SetM.run (h.program x),
      ∃ k ∈ SetM.run (h.environment y.mode y.state),
        ∃ c ∈ SetM.run (unmonitored k y.command y.state y.time),
          c ∉ SetM.run (h.controller k y.command y.state y.time) := by
  by_contra hNone
  push Not at hNone
  obtain ⟨x, hx, y, hy, hPost⟩ := hm.counterexample
  exact hPost (hSafe x hx y (h.program_subset_of_controller _ _ x
    (fun y hy k hk _ hc => hNone x hx y hy k hk _ hc) hy))

end HybridModel

/-! ## Time-triggered models -/

namespace TimedModel

variable {K S C D : Type} [Evolvable D S] {plant : Plant K S C D}

/-- The flow, unfolded. -/
theorem flow_def (m : TimedModel plant) (k : K) (c : C) (s : S) :
    m.flow k c s = evolve (plant.dynamics k c, timeODE)
      (fun (s, d) => d ≤ (m.period : ℝ) ∧ plant.domain k s) (s, 0) := by
  rw [m.flow_eq]
  rfl

/-- One cycle of a safe time-triggered model keeps the invariant. -/
theorem Safety.step {m : TimedModel plant} {inv : K → C → S → Prop}
    (safety : m.Safety inv) (x : Config K C S) (hx : inv x.mode x.command x.state) :
    ∀ y ∈ SetM.run (m.step x), inv y.mode y.command y.state := by
  intro y hy
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_pure, Prod.exists] at hy
  obtain ⟨k, hk, c, hc, s, d, hs, rfl⟩ := hy
  exact safety.controller _ _ _ _ (safety.environment _ _ _ hx k hk) c hc (_, 0) ⟨rfl, rfl⟩ (s, d)
    hs

/-- Every run of a safe time-triggered model keeps the invariant. -/
theorem Safety.ensures {m : TimedModel plant} {inv : K → C → S → Prop}
    (safety : m.Safety inv) (x : Config K C S) (hx : inv x.mode x.command x.state) :
    ∀ y ∈ SetM.run (m.program x), inv y.mode y.command y.state :=
  m.program_invariant (fun x => inv x.mode x.command x.state) safety.step x hx

/-- Every cycle ends in the plant's domain. -/
theorem step_domain (m : TimedModel plant) (x : Config K C S) :
    ∀ y ∈ SetM.run (m.step x), plant.domain y.mode y.state := by
  intro y hy
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_pure, Prod.exists] at hy
  obtain ⟨k, _, c, _, s, d, hs, rfl⟩ := hy
  exact (SemanticODE.evolveSemantic_domain_at_end _ _ hs).2

/-- A cycle given by a trajectory of the plant that lasts at most one period. -/
theorem mem_step_of_evolution (m : TimedModel plant) (x : Config K C S) {k : K} {c : C}
    (hk : k ∈ SetM.run (m.environment x.mode x.state))
    (hc : c ∈ SetM.run (m.controller k x.command x.state x.time))
    {d : ℝ} (hd : 0 ≤ d) (hdPeriod : d ≤ m.period) {traj : ℝ → S}
    (hEvol : IsEvolution traj (Evolvable.denotation (plant.dynamics k c)) (plant.domain k)
      (m.reset k c x.state) d) :
    ⟨k, c, traj d, x.time + d⟩ ∈ SetM.run (m.step x) := by
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_pure, Prod.exists]
  refine ⟨k, hk, c, hc, traj d, d, ?_, rfl⟩
  exact SemanticODE.mem_evolveSemantic _ _ _ d (fun t => (traj t, t)) hd
    ⟨Prod.ext hEvol.1 rfl, fun t ht => ⟨ht.2.trans hdPeriod, hEvol.2.1 t ht⟩, hEvol.2.2,
      fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩

/-- Progress from trajectories: from every state of the domain, some environment move and some
decision admit a trajectory of positive duration. -/
theorem hasProgress_of_evolution (m : TimedModel plant)
    (h : ∀ k c s t, plant.domain k s →
      ∃ k' ∈ SetM.run (m.environment k s), ∃ c' ∈ SetM.run (m.controller k' c s t),
        ∃ d : ℝ, 0 < d ∧ d ≤ m.period ∧ ∃ traj : ℝ → S,
          IsEvolution traj (Evolvable.denotation (plant.dynamics k' c')) (plant.domain k')
            (m.reset k' c' s) d) :
    ∀ x, plant.domain x.mode x.state → m.HasProgress x := by
  intro x hx
  obtain ⟨k, hk, c, hc, d, hd, hdPeriod, traj, hEvol⟩ := h x.mode x.command x.state x.time hx
  exact ⟨_, m.mem_step_of_evolution x hk hc hd.le hdPeriod hEvol, lt_add_of_pos_right _ hd⟩

/-- Divergence from a uniform gain: from every state of the domain some run gains `δ > 0`. -/
theorem diverges_of_uniform (m : TimedModel plant) {δ : ℝ} (hδ : 0 < δ)
    (hGain : ∀ x : Config K C S, plant.domain x.mode x.state →
      ∃ y ∈ SetM.run (m.program x), x.time + δ ≤ y.time) :
    ∀ x, plant.domain x.mode x.state → m.Diverges x :=
  m.toHybridModel.diverges_of_uniform m.step_domain hδ hGain

/-- A flow can start exactly where the plant's domain holds. -/
theorem flow_nonempty_iff (m : TimedModel plant) (k : K) (c : C) (s : S) :
    (SetM.run (m.flow k c s)).Nonempty ↔ plant.domain k s := by
  rw [flow_def]
  constructor
  · rintro ⟨p, hp⟩
    exact (SemanticODE.evolveSemantic_domain_at_start _ _ hp).2
  · intro h
    refine ⟨(s, 0), SemanticODE.mem_evolveSemantic _ _ _ 0 (fun t => (s, t)) le_rfl
      ⟨rfl, fun t ht => ⟨ht.2.trans m.period.2.le, h⟩, Evolvable.zero_duration _ _,
        fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩⟩

/-- Where every decision can start its flow, some cycle takes no time. -/
theorem exists_step_of_ready (m : TimedModel plant) {x : Config K C S}
    (hx : m.Ready x) :
    ∃ y ∈ SetM.run (m.step x), y.time = x.time ∧ plant.domain y.mode y.state := by
  obtain ⟨k, hk⟩ := m.toControlLoop.environment_total x.mode x.state
  obtain ⟨c, hc⟩ := m.controller_total k x.command x.state x.time
  have hy := m.mem_step_of_evolution x hk hc le_rfl m.period.2.le (traj := fun _ => _)
    ⟨rfl, fun _ _ => (m.flow_nonempty_iff _ _ _).mp (hx k hk c hc),
      Evolvable.zero_duration _ _⟩
  exact ⟨_, hy, add_zero _, m.step_domain x _ hy⟩

/-- The first way: safety and readiness, proved by any method, and divergence on the domain. -/
theorem verified_of_diverges (m : TimedModel plant)
    {pre post : Config K C S → Prop}
    (hSafe : ∀ x, pre x → ∀ y ∈ SetM.run (m.program x), post y)
    (hReady : ∀ x, pre x → ∀ y ∈ SetM.run (m.program x), m.Ready y)
    (hDiv : ∀ x, plant.domain x.mode x.state → m.Diverges x) (hPreSat : ∃ x, pre x)
    (hPostFals : ∃ x, ¬ post x) : m.Verified pre post :=
  m.toHybridModel.verified_of_diverges (fun _ hx => m.exists_step_of_ready hx) hSafe hReady hDiv
    hPreSat hPostFals

/-- The plant's domain holds along every flow, so it can be added to any region. -/
theorem _root_.CPSLib.Plant.StaysIn.and_domain {region : S → Prop} {period : PosReal}
    {k : K} {c : C} {s : S} (h : plant.StaysIn region period k c s) :
    plant.StaysIn (fun s => region s ∧ plant.domain k s) period k c s := by
  rintro p hp ⟨s', t⟩ hq
  exact ⟨h p hp (s', t) hq, (SemanticODE.evolveSemantic_domain_at_end _ _ hq).2⟩

/-- The domain can be added to the invariant of a safety argument, if the environment keeps it. -/
theorem Safety.and_domain {m : TimedModel plant} {inv : K → C → S → Prop}
    (safety : m.Safety inv)
    (hEnvironment : ∀ k s, plant.domain k s →
      ∀ k' ∈ SetM.run (m.environment k s), plant.domain k' s) :
    m.Safety (fun k c s => inv k c s ∧ plant.domain k s) where
  environment k c s h k' hk' :=
    ⟨safety.environment k c s h.1 k' hk', hEnvironment k s h.2 k' hk'⟩
  controller k c s t h c' hc' := (safety.controller k c s t h.1 c' hc').and_domain

/-- The second way: a safety argument whose invariant only admits decisions that can be carried out,
and divergence on the domain. -/
theorem Safety.verified {m : TimedModel plant}
    {inv : K → C → S → Prop} (safety : m.Safety inv)
    (hAdmissible : ∀ k c s t, inv k c s → ∀ c' ∈ SetM.run (m.controller k c s t),
      plant.domain k (m.reset k c' s))
    (hDiv : ∀ x, plant.domain x.mode x.state → m.Diverges x) {pre post : Config K C S → Prop}
    (hPre : ∀ x, pre x → inv x.mode x.command x.state)
    (hPost : ∀ x, inv x.mode x.command x.state → post x) (hPreSat : ∃ x, pre x)
    (hPostFals : ∃ x, ¬ post x) :
    m.Verified pre post :=
  m.verified_of_diverges
    (fun x hx y hy => hPost y (safety.ensures x (hPre x hx) y hy))
    (fun x hx y hy k hk c hc => (m.flow_nonempty_iff _ _ _).mpr (hAdmissible k y.command y.state
      y.time (safety.environment _ _ _ (safety.ensures x (hPre x hx) y hy) k hk) c hc))
    hDiv hPreSat hPostFals

end TimedModel

/-- The countdown-margin rule of the current API, for the extended plant. -/
theorem Plant.staysIn_pos_of_reserve {K S C D : Type} [Evolvable D S]
    (plant : Plant K S C D) (period : PosReal) {k : K} {c : C} {s : S}
    (margin : S → ℝ) (reserve deriv : S × ℝ → ℝ)
    (hPrime : HasPrime (Evolvable.denotation (plant.dynamics k c, timeODE))
      (fun (s, t) => t ≤ (period : ℝ) ∧ plant.domain k s)
      (fun (s, t) => margin s - reserve (s, t)) deriv)
    (hInit : reserve (s, 0) < margin s)
    (hDeriv : ∀ s (t : ℝ), t ≤ (period : ℝ) → plant.domain k s → 0 ≤ deriv (s, t))
    (hReserve : ∀ s (t : ℝ), t ≤ (period : ℝ) → plant.domain k s → 0 ≤ reserve (s, t)) :
    plant.StaysIn (fun s => 0 < margin s) period k c s := by
  unfold Plant.StaysIn
  apply dC (cut := fun (s, t) => 0 < margin s - reserve (s, t))
  · apply dIgt (fun (s, t) => margin s - reserve (s, t)) deriv hPrime
    · rintro ⟨s, t⟩ ⟨rfl, rfl⟩
      exact sub_pos.mpr hInit
    · rintro ⟨s, t⟩ ⟨ht, hdom⟩
      exact hDeriv s t ht hdom
  · exact dW fun ⟨s, t⟩ ⟨⟨ht, hdom⟩, hPos⟩ =>
      hPos.trans_le (sub_le_self _ (hReserve s t ht hdom))

/-- Non-strict twin of `Plant.staysIn_pos_of_reserve`. -/
theorem Plant.staysIn_nonneg_of_reserve {K S C D : Type} [Evolvable D S]
    (plant : Plant K S C D) (period : PosReal) {k : K} {c : C} {s : S}
    (margin : S → ℝ) (reserve deriv : S × ℝ → ℝ)
    (hPrime : HasPrime (Evolvable.denotation (plant.dynamics k c, timeODE))
      (fun (s, t) => t ≤ (period : ℝ) ∧ plant.domain k s)
      (fun (s, t) => margin s - reserve (s, t)) deriv)
    (hInit : reserve (s, 0) ≤ margin s)
    (hDeriv : ∀ s (t : ℝ), t ≤ (period : ℝ) → plant.domain k s → 0 ≤ deriv (s, t))
    (hReserve : ∀ s (t : ℝ), t ≤ (period : ℝ) → plant.domain k s → 0 ≤ reserve (s, t)) :
    plant.StaysIn (fun s => 0 ≤ margin s) period k c s := by
  unfold Plant.StaysIn
  apply dC (cut := fun (s, t) => 0 ≤ margin s - reserve (s, t))
  · apply dIge (fun (s, t) => margin s - reserve (s, t)) deriv hPrime
    · rintro ⟨s, t⟩ ⟨rfl, rfl⟩
      exact sub_nonneg.mpr hInit
    · rintro ⟨s, t⟩ ⟨ht, hdom⟩
      exact hDeriv s t ht hdom
  · exact dW fun ⟨s, t⟩ ⟨⟨ht, hdom⟩, hNonneg⟩ =>
      hNonneg.trans (sub_le_self _ (hReserve s t ht hdom))

/-! ## Multi-event models -/

namespace MultiEventModel

variable {K S C D ι : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant K S C D}

/-- The flow, unfolded. -/
theorem flow_def (m : MultiEventModel plant ι) (k : K) (c : C) (s : S) :
    m.flow k c s = (do
      let i ← choose ι
      evolve (plant.dynamics k c, timeODE)
        (fun (s, _) => m.regions i k s ∧ plant.domain k s) (s, 0)) := by
  rw [m.flow_eq]
  rfl

/-- Every limit point of the evolution domain inside a region lies in it. -/
theorem mem_region_of_closure (m : MultiEventModel plant ι) {i : ι} {k : K} {st : S}
    (h : st ∈ closure {s | m.regions i k s ∧ plant.domain k s}) :
    m.regions i k st ∧ plant.domain k st := by
  rwa [(m.regions_closed i k).closure_eq] at h

/-- Every cycle ends in the plant's domain. -/
theorem step_domain (m : MultiEventModel plant ι) (x : Config K C S) :
    ∀ y ∈ SetM.run (m.step x), plant.domain y.mode y.state := by
  intro y hy
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_choose, true_and, mem_run_pure,
    Prod.exists] at hy
  obtain ⟨k, _, c, _, s, d, ⟨i, hs⟩, rfl⟩ := hy
  exact (SemanticODE.evolveSemantic_domain_at_end _ _ hs).2

/-- A cycle given by a trajectory of the plant inside one of the regions. -/
theorem mem_step_of_evolution (m : MultiEventModel plant ι) (x : Config K C S) {k : K} {c : C}
    (hk : k ∈ SetM.run (m.environment x.mode x.state))
    (hc : c ∈ SetM.run (m.controller k x.command x.state x.time))
    {d : ℝ} (hd : 0 ≤ d) {traj : ℝ → S}
    (hEvol : ∃ i, IsEvolution traj (Evolvable.denotation (plant.dynamics k c))
        (fun s => m.regions i k s ∧ plant.domain k s) (m.reset k c x.state) d) :
    ⟨k, c, traj d, x.time + d⟩ ∈ SetM.run (m.step x) := by
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_choose, true_and, mem_run_pure,
    Prod.exists]
  obtain ⟨i, hEvol⟩ := hEvol
  exact ⟨k, hk, c, hc, traj d, d, ⟨i, SemanticODE.mem_evolveSemantic _ _ _ d
    (fun t => (traj t, t)) hd ⟨Prod.ext hEvol.1 rfl, hEvol.2.1, hEvol.2.2,
      fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩⟩, rfl⟩

/-- Progress from trajectories: from every state of the domain, some environment move and some
decision admit a trajectory of positive duration inside one of the regions. -/
theorem hasProgress_of_evolution (m : MultiEventModel plant ι)
    (h : ∀ k c s t, plant.domain k s →
      ∃ k' ∈ SetM.run (m.environment k s), ∃ c' ∈ SetM.run (m.controller k' c s t),
        ∃ d : ℝ, 0 < d ∧ ∃ traj : ℝ → S, ∃ i,
          IsEvolution traj (Evolvable.denotation (plant.dynamics k' c'))
            (fun s => m.regions i k' s ∧ plant.domain k' s) (m.reset k' c' s) d) :
    ∀ x, plant.domain x.mode x.state → m.HasProgress x := by
  intro x hx
  obtain ⟨k, hk, c, hc, d, hd, traj, hEvol⟩ := h x.mode x.command x.state x.time hx
  exact ⟨_, m.mem_step_of_evolution x hk hc hd.le hEvol, lt_add_of_pos_right _ hd⟩

/-- Divergence from a uniform gain: from every state of the domain some run gains `δ > 0`. -/
theorem diverges_of_uniform (m : MultiEventModel plant ι) {δ : ℝ} (hδ : 0 < δ)
    (hGain : ∀ x : Config K C S, plant.domain x.mode x.state →
      ∃ y ∈ SetM.run (m.program x), x.time + δ ≤ y.time) :
    ∀ x, plant.domain x.mode x.state → m.Diverges x :=
  m.toHybridModel.diverges_of_uniform m.step_domain hδ hGain

/-- A flow can start exactly where the plant's domain holds. -/
theorem flow_nonempty_iff (m : MultiEventModel plant ι) (k : K) (c : C) (s : S) :
    (SetM.run (m.flow k c s)).Nonempty ↔ plant.domain k s := by
  rw [flow_def]
  constructor
  · rintro ⟨p, hp⟩
    simp only [mem_run_bind, mem_run_choose, true_and] at hp
    obtain ⟨_, hp⟩ := hp
    exact (SemanticODE.evolveSemantic_domain_at_start _ _ hp).2
  · intro h
    obtain ⟨i, hi⟩ := m.covers_whole k s h
    refine ⟨(s, 0), ?_⟩
    simp only [mem_run_bind, mem_run_choose, true_and]
    exact ⟨i, SemanticODE.mem_evolveSemantic _ _ _ 0 (fun t => (s, t)) le_rfl
      ⟨rfl, fun _ _ => ⟨hi, h⟩, Evolvable.zero_duration _ _,
        fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩⟩

/-- Where every decision can start its flow, some cycle takes no time. -/
theorem exists_step_of_ready (m : MultiEventModel plant ι) {x : Config K C S}
    (hx : m.Ready x) :
    ∃ y ∈ SetM.run (m.step x), y.time = x.time ∧ plant.domain y.mode y.state := by
  obtain ⟨k, hk⟩ := m.toControlLoop.environment_total x.mode x.state
  obtain ⟨c, hc⟩ := m.controller_total k x.command x.state x.time
  have hw := (m.flow_nonempty_iff _ _ _).mp (hx k hk c hc)
  obtain ⟨i, hi⟩ := m.covers_whole _ _ hw
  have hy :
      (⟨k, c, m.reset k c x.state, x.time + 0⟩ : Config K C S) ∈ SetM.run (m.step x) :=
    m.mem_step_of_evolution x hk hc le_rfl (traj := fun _ => m.reset k c x.state)
      ⟨i, rfl, fun _ _ => ⟨hi, hw⟩, Evolvable.zero_duration _ _⟩
  exact ⟨_, hy, add_zero _, m.step_domain x _ hy⟩

/-- The first way: safety and readiness, proved by any method, and divergence on the domain. -/
theorem verified_of_diverges (m : MultiEventModel plant ι)
    {pre post : Config K C S → Prop}
    (hSafe : ∀ x, pre x → ∀ y ∈ SetM.run (m.program x), post y)
    (hReady : ∀ x, pre x → ∀ y ∈ SetM.run (m.program x), m.Ready y)
    (hDiv : ∀ x, plant.domain x.mode x.state → m.Diverges x) (hPreSat : ∃ x, pre x)
    (hPostFals : ∃ x, ¬ post x) : m.Verified pre post :=
  m.toHybridModel.verified_of_diverges (fun _ hx => m.exists_step_of_ready hx) hSafe hReady hDiv
    hPreSat hPostFals

end MultiEventModel

/-! ## Event-triggered models

The lemmas that do not mention the event region (`step_domain`, `flow_nonempty_iff`,
`exists_step_of_ready`, `verified_of_diverges`, `diverges_of_uniform`) are those of
`MultiEventModel`, reached by dot notation. -/

namespace EventModel

variable {K S C D : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant K S C D}

/-- The event region within the domain is closed. -/
theorem event_closed (e : EventModel plant) (k : K) :
    IsClosed {s | e.event k s ∧ plant.domain k s} := by
  have h := e.regions_closed true k
  rwa [e.regions_eq] at h

/-- The region beyond the event boundary within the domain is closed. -/
theorem outside_closed (e : EventModel plant) (k : K) :
    IsClosed {s | e.outside k s ∧ plant.domain k s} := by
  have h := e.regions_closed false k
  rwa [e.regions_eq] at h

/-- Every state of the plant's domain lies in the event region or beyond it. -/
theorem mem_event_or_outside (e : EventModel plant) {k : K} {st : S} (hd : plant.domain k st) :
    e.event k st ∨ e.outside k st := by
  obtain ⟨b, hb⟩ := e.covers_whole k st hd
  rw [e.regions_eq] at hb
  cases b
  · exact Or.inr hb
  · exact Or.inl hb

/-- Every limit point of the evolution domain inside the event region lies in it. -/
theorem mem_event_of_closure (e : EventModel plant) {k : K} {st : S}
    (h : st ∈ closure {s | e.event k s ∧ plant.domain k s}) :
    e.event k st ∧ plant.domain k st := by
  rwa [(e.event_closed k).closure_eq] at h

/-- Every limit point of the evolution domain beyond the event boundary lies in it. -/
theorem mem_outside_of_closure (e : EventModel plant) {k : K} {st : S}
    (h : st ∈ closure {s | e.outside k s ∧ plant.domain k s}) :
    e.outside k st ∧ plant.domain k st := by
  rwa [(e.outside_closed k).closure_eq] at h

/-- A state of the domain approached from outside the event region lies beyond it: the flow can
resume across the event boundary. This is the coverage of the closed complement, relative to the
domain, and it follows from `covers_whole` and `outside_closed`. -/
theorem mem_outside_of_closure_not_event (e : EventModel plant) {k : K} {st : S}
    (h : st ∈ closure {s | ¬ e.event k s ∧ plant.domain k s}) : e.outside k st := by
  refine (e.mem_outside_of_closure (closure_mono ?_ h)).1
  rintro s ⟨hne, hs⟩
  exact ⟨(e.mem_event_or_outside hs).resolve_left hne, hs⟩

/-- The flow, unfolded: inside the event region, or along and beyond its boundary. -/
theorem flow_def (e : EventModel plant) (k : K) (c : C) (s : S) :
    e.flow k c s =
      (evolve (plant.dynamics k c, timeODE)
        (fun (s, _) => e.event k s ∧ plant.domain k s) (s, 0)
      <|>
      evolve (plant.dynamics k c, timeODE)
        (fun (s, _) => e.outside k s ∧ plant.domain k s) (s, 0)) := by
  refine Set.ext fun p => ?_
  change p ∈ SetM.run (e.flow k c s) ↔ p ∈ SetM.run (_ <|> _)
  rw [MultiEventModel.flow_def, e.regions_eq]
  simp only [mem_run_bind, mem_run_choose, mem_run_orElse, true_and, Bool.exists_bool,
    ↓reduceIte, Bool.false_eq_true]
  exact Or.comm

/-- A command issued strictly inside the event region needs no further argument. -/
theorem keepsRegion_of_inside (e : EventModel plant) (k : K) (c : C) (s : S)
    (h : ¬ e.outside k s) : e.KeepsRegion k c s := by
  rintro s₀ rfl s' hs'
  exact absurd (SemanticODE.evolveSemantic_domain_at_start _ _ hs').1 h

/-- One cycle of a safe event-triggered model stays in the event region. -/
theorem Safety.step {e : EventModel plant} (safety : e.Safety) (x : Config K C S)
    (hx : e.event x.mode x.state) :
    ∀ y ∈ SetM.run (e.step x), e.event y.mode y.state := by
  intro y hy
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_orElse, mem_run_pure,
    Prod.exists] at hy
  obtain ⟨k, hk, c, hc, s, d, hIn | hOut, rfl⟩ := hy
  · exact (SemanticODE.evolveSemantic_domain_at_end _ _ hIn).1
  · exact safety.controller _ _ _ _ (safety.environment _ _ hx k hk) c hc _ rfl s
      (mem_evolve_of_clocked _ (fun s => e.outside k s ∧ plant.domain k s) hOut)

/-- Every run of a safe event-triggered model stays in the event region. -/
theorem Safety.ensures {e : EventModel plant} (safety : e.Safety) (x : Config K C S)
    (hx : e.event x.mode x.state) :
    ∀ y ∈ SetM.run (e.program x), e.event y.mode y.state :=
  e.program_invariant (fun x => e.event x.mode x.state) safety.step x hx

/-- A cycle given by a trajectory of the plant inside the event region, or along and beyond its
boundary. -/
theorem mem_step_of_evolution (e : EventModel plant) (x : Config K C S) {k : K} {c : C}
    (hk : k ∈ SetM.run (e.environment x.mode x.state))
    (hc : c ∈ SetM.run (e.controller k x.command x.state x.time))
    {d : ℝ} (hd : 0 ≤ d) {traj : ℝ → S}
    (hEvol : IsEvolution traj (Evolvable.denotation (plant.dynamics k c))
        (fun s => e.event k s ∧ plant.domain k s) (e.reset k c x.state) d ∨
      IsEvolution traj (Evolvable.denotation (plant.dynamics k c))
        (fun s => e.outside k s ∧ plant.domain k s) (e.reset k c x.state) d) :
    ⟨k, c, traj d, x.time + d⟩ ∈ SetM.run (e.step x) := by
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_orElse, mem_run_pure, Prod.exists]
  refine ⟨k, hk, c, hc, traj d, d, ?_, rfl⟩
  rcases hEvol with hEvol | hEvol
  · exact Or.inl (SemanticODE.mem_evolveSemantic _ _ _ d (fun t => (traj t, t)) hd
      ⟨Prod.ext hEvol.1 rfl, hEvol.2.1, hEvol.2.2,
        fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩)
  · exact Or.inr (SemanticODE.mem_evolveSemantic _ _ _ d (fun t => (traj t, t)) hd
      ⟨Prod.ext hEvol.1 rfl, hEvol.2.1, hEvol.2.2,
        fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩)

/-- Progress from trajectories: from every state of the domain, some environment move and some
decision admit a trajectory of positive duration inside the event region, or along and beyond
its boundary. -/
theorem hasProgress_of_evolution (e : EventModel plant)
    (h : ∀ k c s t, plant.domain k s →
      ∃ k' ∈ SetM.run (e.environment k s), ∃ c' ∈ SetM.run (e.controller k' c s t),
        ∃ d : ℝ, 0 < d ∧ ∃ traj : ℝ → S,
          IsEvolution traj (Evolvable.denotation (plant.dynamics k' c'))
              (fun s => e.event k' s ∧ plant.domain k' s)
              (e.reset k' c' s) d ∨
            IsEvolution traj (Evolvable.denotation (plant.dynamics k' c'))
              (fun s => e.outside k' s ∧ plant.domain k' s)
              (e.reset k' c' s) d) :
    ∀ x, plant.domain x.mode x.state → e.HasProgress x := by
  intro x hx
  obtain ⟨k, hk, c, hc, d, hd, traj, hEvol⟩ := h x.mode x.command x.state x.time hx
  exact ⟨_, e.mem_step_of_evolution x hk hc hd.le hEvol, lt_add_of_pos_right _ hd⟩

/-- The second way: a safety argument whose event region only admits decisions that can be carried
out, and divergence on the domain. -/
theorem Safety.verified {e : EventModel plant} (safety : e.Safety)
    (hAdmissible : ∀ k c s t, e.event k s →
      ∀ c' ∈ SetM.run (e.controller k c s t), plant.domain k (e.reset k c' s))
    (hDiv : ∀ x, plant.domain x.mode x.state → e.Diverges x) {pre post : Config K C S → Prop}
    (hPre : ∀ x, pre x → e.event x.mode x.state)
    (hPost : ∀ x, e.event x.mode x.state → post x) (hPreSat : ∃ x, pre x)
    (hPostFals : ∃ x, ¬ post x) :
    e.Verified pre post :=
  e.verified_of_diverges
    (fun x hx y hy => hPost y (safety.ensures x (hPre x hx) y hy))
    (fun x hx y hy k hk c hc => (e.flow_nonempty_iff _ _ _).mpr (hAdmissible k y.command y.state
      y.time (safety.environment _ _ (safety.ensures x (hPre x hx) y hy) k hk) c hc))
    hDiv hPreSat hPostFals

end EventModel

/-! ## Time-triggered refines event-triggered -/

namespace TimedModel

variable {K S C D : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant K S C D}

/-- A periodic flow that stays in a region contained in the event region is an event flow. -/
theorem flow_subset_event_flow (m : TimedModel plant) (e : EventModel plant)
    {k : K} {c : C} {s : S} {region : S → Prop}
    (hStay : plant.StaysIn region m.period k c s)
    (hRegion : ∀ s, region s → e.event k s) :
    SetM.run (m.flow k c s) ⊆ SetM.run (e.flow k c s) := by
  intro p hp
  rw [m.flow_def] at hp
  rw [e.flow_def, mem_run_orElse]
  obtain ⟨d, hd, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp hp
  have hAlong : ∀ τ ∈ Set.Icc (0 : ℝ) d, region (traj τ).1 := by
    intro τ hτ
    have hSub : Set.Icc (0 : ℝ) τ ⊆ Set.Icc 0 d := fun x hx => ⟨hx.1, hx.2.trans hτ.2⟩
    have hPrefix : IsEvolution traj (Evolvable.denotation (plant.dynamics k c, timeODE))
        (fun (s, t) => t ≤ (m.period : ℝ) ∧ plant.domain k s) (s, 0) τ :=
      ⟨hEvol.1, fun x hx => hEvol.2.1 x (hSub hx),
        Evolvable.rest_closed _ traj hSub hEvol.2.2⟩
    exact hStay (s, 0) ⟨rfl, rfl⟩ (traj τ)
      (SemanticODE.mem_evolveSemantic _ _ _ τ traj hτ.1 hPrefix)
  refine Or.inl ((mem_evolve_iff _ _ _ _).mpr ⟨d, hd, traj, ⟨hEvol.1, ?_, hEvol.2.2⟩, hEnd⟩)
  intro τ hτ
  exact ⟨hRegion _ (hAlong τ hτ), (hEvol.2.1 τ hτ).2⟩

/-- One refinement theorem for models with and without modes: a time-triggered model with a
safety argument refines an event-triggered model over the same plant when the invariant of that
argument lies in the event region and its environment and decisions are among the event
model's. -/
theorem refines_event (m : TimedModel plant) (e : EventModel plant)
    {inv : K → C → S → Prop} (safety : m.Safety inv)
    (hRegion : ∀ k c s, inv k c s → e.event k s)
    (hEnvironment : ∀ k c s, inv k c s →
      SetM.run (m.environment k s) ⊆ SetM.run (e.environment k s))
    (hController : ∀ k c s t, inv k c s →
      SetM.run (m.controller k c s t) ⊆ SetM.run (e.controller k c s t))
    (hReset : ∀ k c s, m.reset k c s = e.reset k c s)
    (x : Config K C S) (hx : inv x.mode x.command x.state) :
    SetM.run (m.program x) ⊆ SetM.run (e.program x) := by
  have hStep : ∀ z, (z ∈ SetM.run (e.program x) ∧ inv z.mode z.command z.state) →
      ∀ w ∈ SetM.run (m.step z),
        w ∈ SetM.run (e.program x) ∧ inv w.mode w.command w.state := by
    rintro z ⟨hzReach, hzInv⟩ w hw
    refine ⟨e.mem_program_step hzReach ?_, safety.step z hzInv w hw⟩
    simp only [HybridModel.step, mem_run_bind, mem_run_pure, Prod.exists] at hw ⊢
    obtain ⟨k, hk, c, hc, s, d, hs, rfl⟩ := hw
    have hk' := safety.environment _ _ _ hzInv k hk
    have hStay : plant.StaysIn (inv k c) m.period k c (m.reset k c z.state) :=
      safety.controller _ _ _ _ hk' c hc
    refine ⟨k, hEnvironment _ _ _ hzInv hk, c, hController _ _ _ _ hk' hc, s, d, ?_, rfl⟩
    rw [← hReset]
    exact m.flow_subset_event_flow e hStay (hRegion k c) hs
  intro y hy
  exact (m.program_invariant
    (fun z => z ∈ SetM.run (e.program x) ∧ inv z.mode z.command z.state)
    hStep x ⟨e.mem_program_self x, hx⟩ y hy).1

end TimedModel

/-! ## Controller combinators -/

namespace Controller

variable {K S C : Type}

@[simp] theorem mem_withFallback {nominal fallback : Controller K S C} {k : K} {c c' : C}
    {s : S} {t : ℝ} : c' ∈ SetM.run (nominal.withFallback fallback k c s t) ↔
      c' ∈ SetM.run (fallback k c s t) ∨ c' ∈ SetM.run (nominal k c s t) :=
  Iff.rfl

/-- A controller with a fallback always has an answer if its fallback has, whatever the
nominal part. -/
theorem withFallback_total {fallback : Controller K S C}
    (h : ∀ k c s t, (SetM.run (fallback k c s t)).Nonempty) (nominal : Controller K S C)
    (k : K) (c : C) (s : S) (t : ℝ) :
    (SetM.run (nominal.withFallback fallback k c s t)).Nonempty :=
  (h k c s t).mono Set.subset_union_left

/-- A property of every decision of `nominal.withFallback fallback` splits into one obligation
for the fallback and one for the nominal part, e.g. for the `controller` field of a
safety argument. -/
theorem forall_mem_withFallback {nominal fallback : Controller K S C} {k : K} {c : C} {s : S}
    {t : ℝ} {P : C → Prop} : (∀ c' ∈ SetM.run (nominal.withFallback fallback k c s t), P c') ↔
      (∀ c' ∈ SetM.run (fallback k c s t), P c') ∧
        ∀ c' ∈ SetM.run (nominal k c s t), P c' := by
  simp only [mem_withFallback, or_imp, forall_and]

@[simp] theorem mem_withGuard {nominal : Controller K S C} {permits : K → S → C → Prop}
    {k : K} {c c' : C} {s : S} {t : ℝ} : c' ∈ SetM.run (nominal.withGuard permits k c s t) ↔
      c' ∈ SetM.run (nominal k c s t) ∧ permits k s c' := by
  simp only [withGuard, mem_run_bind, mem_run_pure]
  constructor
  · rintro ⟨a, ha, _, hp, rfl⟩
    exact ⟨ha, hp⟩
  · rintro ⟨ha, hp⟩
    exact ⟨c', ha, (), hp, rfl⟩

/-- Dropping a guard only adds decisions. -/
theorem withGuard_subset (nominal : Controller K S C) (permits : K → S → C → Prop) (k : K)
    (c : C) (s : S) (t : ℝ) :
    SetM.run (nominal.withGuard permits k c s t) ⊆ SetM.run (nominal k c s t) :=
  fun _ h => (mem_withGuard.mp h).1

/-- Dropping the monitor only adds decisions: the `relaxes` field of `MonitorNeeded` for a
monitored controller. -/
theorem monitored_subset (fallback proposals : Controller K S C)
    (permits : K → S → C → Prop) (k : K) (c : C) (s : S) (t : ℝ) :
    SetM.run (monitored fallback proposals permits k c s t) ⊆
      SetM.run (proposals.withFallback fallback k c s t) :=
  Set.union_subset_union_right _ (withGuard_subset proposals permits k c s t)

/-- A monitored controller always has an answer if its fallback has. -/
theorem monitored_total {fallback proposals : Controller K S C} {permits : K → S → C → Prop}
    (h : ∀ k c s t, (SetM.run (fallback k c s t)).Nonempty) (k : K) (c : C) (s : S) (t : ℝ) :
    (SetM.run (monitored fallback proposals permits k c s t)).Nonempty :=
  (h k c s t).mono Set.subset_union_left

/-- Sensing keeps totality if every state has a measurement. -/
theorem observing_total {O : Type} {sense : K → S → SetM O} {ctrl : Controller K O C}
    (hSense : ∀ k s, (SetM.run (sense k s)).Nonempty)
    (hCtrl : ∀ k c o t, (SetM.run (ctrl k c o t)).Nonempty) (k : K) (c : C) (s : S) (t : ℝ) :
    (SetM.run (observing sense ctrl k c s t)).Nonempty := by
  obtain ⟨o, ho⟩ := hSense k s
  obtain ⟨c', hc'⟩ := hCtrl k c o t
  exact ⟨c', (mem_run_bind _ _ _).mpr ⟨o, ho, hc'⟩⟩

/-- A population always has an answer if every agent has. -/
theorem forEach_total {I A : Type} {active : K → Set I} {agent : I → Controller K S A}
    (h : ∀ i k a s t, (SetM.run (agent i k a s t)).Nonempty) (k : K) (c : I → A) (s : S)
    (t : ℝ) : (SetM.run (forEach active agent k c s t)).Nonempty := by
  classical
  refine ⟨fun i => if hi : i ∈ active k then (h i k (c i) s t).some else c i, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_true]
    exact (h i k (c i) s t).some_mem
  · intro i hi
    simp only [hi, dite_false]

end Controller

/-! ## A plant family: constant acceleration -/

/-- The closed-form solution of `x' = v`, `v' = a` for the active agents under a fixed command,
for any evolution domain that holds along it. -/
theorem constantAcceleration_evolution {I : Type} (active : Set I) (a x v : I → ℝ)
    (dom : (I → ℝ) × (I → ℝ) → Prop) (d : ℝ)
    (hdom : ∀ t ∈ Set.Icc (0 : ℝ) d,
      dom ((fun i => x i + v i * t + a i * t ^ 2 / 2), (fun i => v i + a i * t))) :
    IsEvolution
      (fun t : ℝ => ((fun i => x i + v i * t + a i * t ^ 2 / 2 : I → ℝ),
        (fun i => v i + a i * t : I → ℝ)))
      (Evolvable.denotation
        ((active, fun (_, v) => (v, a)) : Set I × ((I → ℝ) × (I → ℝ) → (I → ℝ) × (I → ℝ))))
      dom (x, v) d := by
  refine ⟨?_, hdom, ?_⟩
  · ext i <;> simp
  · intro t _
    refine ⟨fun i _ => ?_, fun i _ => ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ => x i + v i * s) (v i) t := by
        simpa using ((hasDerivAt_id t).const_mul (v i)).const_add (x i)
      have h2 : HasDerivAt (fun s : ℝ => a i * s ^ 2 / 2) (a i * t) t := by
        have h := ((hasDerivAt_pow 2 t).const_mul (a i)).div_const (2 : ℝ)
        convert h using 1
        ring
      exact (h1.add h2).hasDerivWithinAt
    · have h : HasDerivAt (fun s : ℝ => v i + a i * s) (a i) t := by
        simpa using ((hasDerivAt_id t).const_mul (a i)).const_add (v i)
      exact h.hasDerivWithinAt

end CPSLib
