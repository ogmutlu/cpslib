import CPSLib.Stdlib.Models
import CPSLib.Stdlib.Helpers
import CPSLib.Core.QODE
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Hybrid models: theorems

The definitions are in `CPSLib.Stdlib.Models`. This file proves what models need about them.
Once for every model (`HybridModel`): the program is the loop of cycles (`program_eq`), the loop
rule, divergence from a uniform gain, `Continues` as `Ready` and `Diverges`, the first way to
prove `Verified`, and what `ControllerNeeded` means. Once for every triggered model
(`TriggeredModel`): the flow unfolded, cycles from trajectories, progress, readiness, condition ②,
and safety from flows that stay in an invariant. For each kind: its flow in readable form, the
generic theorem of its safety argument, and the second way to prove `Verified`. Then the
refinement of event-triggered models by time-triggered ones, the reserve lemmas, the controller
combinators, and the closed-form solution of constant acceleration.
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
      let r ← ForIn.forIn [:n] (x.context, x.command, x.state, x.time) (fun _ r => do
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
  have h' := hMap n (x.context, x.command, x.state, x.time)
  rw [map_eq_bind_pure_comp] at h'
  simp only [bind_assoc, pure_bind] at h'
  exact h'.symm

/-- The program is the loop of cycles. -/
theorem program_eq (h : HybridModel plant) (x : Config K C S) : h.program x = h.iterate x := by
  rw [iterate_eq_tuple]
  simp only [program]

/-- Zero cycles: the program can always stop at once, so `x` is reachable from itself. -/
theorem mem_program_self (h : HybridModel plant) (x : Config K C S) :
    x ∈ SetM.run (h.program x) := by
  simp only [program, mem_run_bind, mem_run_choose, true_and]
  refine ⟨0, ?_⟩
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp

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
    (hSub : ∀ y ∈ SetM.run (h.program x), ∀ k ∈ SetM.run (h.environment y.context y.state),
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
    (hKeep : ∀ x : Config K C S, ∀ y ∈ SetM.run (h.step x), plant.domain y.context y.state)
    {δ : ℝ} (hδ : 0 < δ)
    (hGain : ∀ x : Config K C S, plant.domain x.context x.state →
      ∃ y ∈ SetM.run (h.program x), x.time + δ ≤ y.time) :
    ∀ x, plant.domain x.context x.state → h.Diverges x := by
  have hMany : ∀ n : ℕ, ∀ x : Config K C S, plant.domain x.context x.state →
      ∃ y ∈ SetM.run (h.program x), x.time + n * δ ≤ y.time := by
    intro n
    induction n with
    | zero => exact fun x _ => ⟨x, h.mem_program_self x, by simp⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hGain x hx
      obtain ⟨z, hz, hyz⟩ := ih y (h.program_invariant
        (fun w => plant.domain w.context w.state) (fun w _ => hKeep w) x hx y hy)
      refine ⟨z, h.mem_program_trans hy hz, ?_⟩
      push_cast
      linarith
  intro x hx T
  obtain ⟨n, hn⟩ := exists_nat_ge (T / δ)
  obtain ⟨y, hy, hxy⟩ := hMany n x hx
  have hT : T ≤ n * δ := (div_le_iff₀ hδ).mp hn
  exact ⟨y, hy, by linarith⟩

/-- One cycle from its parts: an environment move, a decision, and a flow of that decision. -/
theorem mem_step_of_flow (h : HybridModel plant) {x : Config K C S} {k : K} {c : C} {s : S}
    {d : ℝ} (hk : k ∈ SetM.run (h.environment x.context x.state))
    (hc : c ∈ SetM.run (h.controller k x.command x.state x.time))
    (hf : (s, d) ∈ SetM.run (h.flow k c (h.reset k c x.state))) :
    ⟨k, c, s, x.time + d⟩ ∈ SetM.run (h.step x) := by
  simp only [step, mem_run_bind, mem_run_pure]
  exact ⟨k, hk, c, hc, (s, d), hf, rfl⟩

/-- Where the run continues, every decision can start its flow. -/
theorem Continues.ready {h : HybridModel plant} {x : Config K C S} (hx : h.Continues x) :
    h.Ready x := by
  intro k hk c hc
  obtain ⟨y, hy, -⟩ := hx k hk c hc 0
  simp only [mem_run_bind] at hy
  obtain ⟨p, hp, -⟩ := hy
  exact ⟨p, hp⟩

/-- Where the run continues, runs reach every time. -/
theorem Continues.diverges {h : HybridModel plant} {x : Config K C S} (hx : h.Continues x) :
    h.Diverges x := by
  intro T
  obtain ⟨k, hk⟩ := h.toControlLoop.environment_total x.context x.state
  obtain ⟨c, hc⟩ := h.controller_total k x.command x.state x.time
  obtain ⟨y, hy, hT⟩ := hx k hk c hc T
  simp only [mem_run_bind] at hy
  obtain ⟨⟨s, d⟩, hf, hy⟩ := hy
  exact ⟨y, h.mem_program_trans
    (h.mem_program_step (h.mem_program_self x) (h.mem_step_of_flow hk hc hf)) hy, hT⟩

/-- The run continues from `x` if every decision at `x` can start its flow and runs reach every
time from wherever a cycle from `x` ends. -/
theorem continues_of_ready (h : HybridModel plant) {x : Config K C S} (hReady : h.Ready x)
    (hDiv : ∀ y ∈ SetM.run (h.step x), h.Diverges y) : h.Continues x := by
  intro k hk c hc T
  obtain ⟨⟨s, d⟩, hf⟩ := hReady k hk c hc
  obtain ⟨z, hz, hT⟩ := hDiv _ (h.mem_step_of_flow hk hc hf) (T - d)
  refine ⟨z, ?_, by simp only at hT; linarith⟩
  simp only [mem_run_bind]
  exact ⟨(s, d), hf, hz⟩

/-- On the configurations a run reaches, `Continues` is exactly `Ready` and `Diverges`. -/
theorem continues_iff (h : HybridModel plant) (x : Config K C S) :
    (∀ y ∈ SetM.run (h.program x), h.Continues y) ↔
      (∀ y ∈ SetM.run (h.program x), h.Ready y) ∧
        (∀ y ∈ SetM.run (h.program x), h.Diverges y) :=
  ⟨fun hx => ⟨fun y hy => (hx y hy).ready, fun y hy => (hx y hy).diverges⟩,
    fun ⟨hReady, hDiv⟩ y hy => h.continues_of_ready (hReady y hy)
      fun z hz => hDiv z (h.mem_program_step hy hz)⟩

/-- The first way to `Verified`: safety and readiness, proved by any method, and divergence on
the domain. `hKeep` is what each model kind contributes: every cycle ends in the domain. -/
theorem verified_of_diverges (h : HybridModel plant)
    (hKeep : ∀ x : Config K C S, ∀ y ∈ SetM.run (h.step x), plant.domain y.context y.state)
    {pre post : Config K C S → Prop}
    (hSafe : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), post y)
    (hReady : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), h.Ready y)
    (hDiv : ∀ x, plant.domain x.context x.state → h.Diverges x)
    (hNontrivial : ∃ x y, pre x ∧ ¬ post y) : h.Verified pre post where
  safe := hSafe
  continues x hx y hy :=
    h.continues_of_ready (hReady x hx y hy) fun z hz => hDiv z (hKeep y z hz)
  nontrivial := hNontrivial

/-- What `ControllerNeeded` means, given safety of the model: some run from `pre` reaches a
configuration where the relaxed controller makes a decision the model's controller does not. So
the violation is not caused by the plant alone. -/
theorem ControllerNeeded.forbidden_decision {h : HybridModel plant}
    {pre post : Config K C S → Prop} {relaxed : Controller K S C}
    (hm : h.ControllerNeeded pre post relaxed)
    (hSafe : ∀ x, pre x → ∀ y ∈ SetM.run (h.program x), post y) :
    ∃ x, pre x ∧ ∃ y ∈ SetM.run (h.program x),
      ∃ k ∈ SetM.run (h.environment y.context y.state),
        ∃ c ∈ SetM.run (relaxed k y.command y.state y.time),
          c ∉ SetM.run (h.controller k y.command y.state y.time) := by
  by_contra hNone
  push Not at hNone
  obtain ⟨x, hx, y, hy, hPost⟩ := hm.counterexample
  exact hPost (hSafe x hx y (h.program_subset_of_controller _ _ x
    (fun y hy k hk _ hc => hNone x hx y hy k hk _ hc) hy))

/-- The claim against a named relaxed controller gives the default one, against any command: a
run of the relaxed controller is a run with any command. -/
theorem ControllerNeeded.of_relaxed {h : HybridModel plant} {pre post : Config K C S → Prop}
    {relaxed : Controller K S C} (hm : h.ControllerNeeded pre post relaxed) :
    h.ControllerNeeded pre post where
  counterexample := by
    obtain ⟨x, hx, y, hy, hPost⟩ := hm.counterexample
    exact ⟨x, hx, y, HybridModel.program_subset_of_controller
      ({ h with
        controller := fun _ _ _ _ => choose C
        controller_total := fun k c s t =>
          (h.controller_total k c s t).mono (Set.subset_univ _) } : HybridModel plant)
      relaxed _ x (fun _ _ _ _ => Set.subset_univ _) hy, hPost⟩

end HybridModel

/-! ## Triggered models

What holds for every kind of `TriggeredModel`: the flow unfolded, one cycle from a trajectory,
proof rules for progress, readiness and the first way to prove `Verified`, condition ② (no run
misses a boundary of its evolution domain), and safety from flows that stay in an invariant. -/

namespace TriggeredModel

variable {K S C D ι : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant K S C D}

/-- The flow, unfolded. -/
theorem flow_def (m : TriggeredModel plant ι) (k : K) (c : C) (s : S) :
    m.flow k c s = (do
      let i ← choose ι
      evolve (plant.dynamics k c, timeODE)
        (fun (s, d) => m.constraints i k c s d ∧ plant.domain k s) (s, 0)) := by
  rw [m.flow_eq]
  rfl

/-- Every cycle ends in the plant's domain. -/
theorem step_domain (m : TriggeredModel plant ι) (x : Config K C S) :
    ∀ y ∈ SetM.run (m.step x), plant.domain y.context y.state := by
  intro y hy
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_choose, true_and, mem_run_pure,
    Prod.exists] at hy
  obtain ⟨k, _, c, _, s, d, ⟨i, hs⟩, rfl⟩ := hy
  exact (SemanticODE.evolveSemantic_domain_at_end _ _ hs).2

/-- A cycle given by a trajectory of the plant inside the domain and, at every time since the
decision, inside the constraint `i`. -/
theorem mem_step_of_evolution (m : TriggeredModel plant ι) (x : Config K C S) {k : K} {c : C}
    (hk : k ∈ SetM.run (m.environment x.context x.state))
    (hc : c ∈ SetM.run (m.controller k x.command x.state x.time))
    {d : ℝ} (hd : 0 ≤ d) (i : ι) {traj : ℝ → S}
    (hEvol : IsEvolution traj (Evolvable.denotation (plant.dynamics k c)) (plant.domain k)
      (m.reset k c x.state) d)
    (hConstraint : ∀ t ∈ Set.Icc 0 d, m.constraints i k c (traj t) t) :
    ⟨k, c, traj d, x.time + d⟩ ∈ SetM.run (m.step x) := by
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_choose, true_and, mem_run_pure,
    Prod.exists]
  refine ⟨k, hk, c, hc, traj d, d, ⟨i, ?_⟩, rfl⟩
  exact SemanticODE.mem_evolveSemantic _ _ _ d (fun t => (traj t, t)) hd
    ⟨Prod.ext hEvol.1 rfl, fun t ht => ⟨hConstraint t ht, hEvol.2.1 t ht⟩, hEvol.2.2,
      fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩

/-- Progress from trajectories: from every state of the domain, some environment move and some
decision admit a trajectory of positive duration inside one of the evolution domains. -/
theorem hasProgress_of_evolution (m : TriggeredModel plant ι)
    (h : ∀ k c s t, plant.domain k s →
      ∃ k' ∈ SetM.run (m.environment k s), ∃ c' ∈ SetM.run (m.controller k' c s t),
        ∃ d : ℝ, 0 < d ∧ ∃ i, ∃ traj : ℝ → S,
          IsEvolution traj (Evolvable.denotation (plant.dynamics k' c')) (plant.domain k')
            (m.reset k' c' s) d ∧ ∀ τ ∈ Set.Icc 0 d, m.constraints i k' c' (traj τ) τ) :
    ∀ x, plant.domain x.context x.state → m.HasProgress x := by
  intro x hx
  obtain ⟨k, hk, c, hc, d, hd, i, traj, hEvol, hConstraint⟩ :=
    h x.context x.command x.state x.time hx
  exact ⟨_, m.mem_step_of_evolution x hk hc hd.le i hEvol hConstraint, lt_add_of_pos_right _ hd⟩

/-- Divergence from a uniform gain: from every state of the domain some run gains `δ > 0`. -/
theorem diverges_of_uniform (m : TriggeredModel plant ι) {δ : ℝ} (hδ : 0 < δ)
    (hGain : ∀ x : Config K C S, plant.domain x.context x.state →
      ∃ y ∈ SetM.run (m.program x), x.time + δ ≤ y.time) :
    ∀ x, plant.domain x.context x.state → m.Diverges x :=
  m.toHybridModel.diverges_of_uniform m.step_domain hδ hGain

/-- A flow can start exactly where some constraint holds at time zero, and the domain. -/
theorem flow_nonempty_iff (m : TriggeredModel plant ι) (k : K) (c : C) (s : S) :
    (SetM.run (m.flow k c s)).Nonempty ↔ (∃ i, m.constraints i k c s 0) ∧ plant.domain k s := by
  rw [flow_def]
  constructor
  · rintro ⟨p, hp⟩
    simp only [mem_run_bind, mem_run_choose, true_and] at hp
    obtain ⟨i, hp⟩ := hp
    have h := SemanticODE.evolveSemantic_domain_at_start _
      (fun q : S × ℝ => m.constraints i k c q.1 q.2 ∧ plant.domain k q.1) hp
    exact ⟨⟨i, h.1⟩, h.2⟩
  · rintro ⟨⟨i, hi⟩, h⟩
    refine ⟨(s, 0), ?_⟩
    simp only [mem_run_bind, mem_run_choose, true_and]
    refine ⟨i, SemanticODE.mem_evolveSemantic _ _ _ 0 (fun t => (s, t)) le_rfl
      ⟨rfl, fun t ht => ?_, Evolvable.zero_duration _ _,
        fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact ⟨hi, h⟩

/-- The first way: safety and readiness, proved by any method, and divergence on the domain. -/
theorem verified_of_diverges (m : TriggeredModel plant ι)
    {pre post : Config K C S → Prop}
    (hSafe : ∀ x, pre x → ∀ y ∈ SetM.run (m.program x), post y)
    (hReady : ∀ x, pre x → ∀ y ∈ SetM.run (m.program x), m.Ready y)
    (hDiv : ∀ x, plant.domain x.context x.state → m.Diverges x)
    (hNontrivial : ∃ x y, pre x ∧ ¬ post y) : m.Verified pre post :=
  m.toHybridModel.verified_of_diverges m.step_domain hSafe hReady hDiv hNontrivial

/-- Condition ② of Tan and Platzer, local progress: a trajectory of the state and the time since
the decision that lies in an evolution domain right after `t₀` already lies in it at `t₀`,
because it is closed. So no run waits for an infinitesimal jump into it. -/
theorem domain_of_enters (m : TriggeredModel plant ι) {i : ι} {k : K} {c : C}
    {traj : ℝ → S × ℝ} {t₀ ε : ℝ} (hε : 0 < ε) (hcont : ContinuousOn traj (Set.Icc t₀ (t₀ + ε)))
    (hin : ∀ t ∈ Set.Ioo t₀ (t₀ + ε),
      m.constraints i k c (traj t).1 (traj t).2 ∧ plant.domain k (traj t).1) :
    m.constraints i k c (traj t₀).1 (traj t₀).2 ∧ plant.domain k (traj t₀).1 := by
  have hlt : t₀ < t₀ + ε := lt_add_of_pos_right t₀ hε
  have hmem : t₀ ∈ closure (Set.Ioo t₀ (t₀ + ε)) := by
    rw [closure_Ioo hlt.ne]; exact ⟨le_rfl, hlt.le⟩
  exact (m.closed i k c).closure_subset
    (((hcont t₀ ⟨le_rfl, hlt.le⟩).mono Set.Ioo_subset_Icc_self).mem_closure hmem
      (t := {(s, t) : S × ℝ | m.constraints i k c s t ∧ plant.domain k s}) (fun t ht => hin t ht))

/-- Condition ② of Tan and Platzer, local exit: a trajectory of the state and the time since the
decision that lies in an evolution domain right before `t₀` still lies in it at `t₀`, because it
is closed. So a flow can run up to the boundary where it leaves its evolution domain. -/
theorem domain_of_exits (m : TriggeredModel plant ι) {i : ι} {k : K} {c : C}
    {traj : ℝ → S × ℝ} {t₀ ε : ℝ} (hε : 0 < ε) (hcont : ContinuousOn traj (Set.Icc (t₀ - ε) t₀))
    (hin : ∀ t ∈ Set.Ioo (t₀ - ε) t₀,
      m.constraints i k c (traj t).1 (traj t).2 ∧ plant.domain k (traj t).1) :
    m.constraints i k c (traj t₀).1 (traj t₀).2 ∧ plant.domain k (traj t₀).1 := by
  have hlt : t₀ - ε < t₀ := sub_lt_self t₀ hε
  have hmem : t₀ ∈ closure (Set.Ioo (t₀ - ε) t₀) := by
    rw [closure_Ioo hlt.ne]; exact ⟨hlt.le, le_rfl⟩
  exact (m.closed i k c).closure_subset
    (((hcont t₀ ⟨hlt.le, le_rfl⟩).mono Set.Ioo_subset_Icc_self).mem_closure hmem
      (t := {(s, t) : S × ℝ | m.constraints i k c s t ∧ plant.domain k s}) (fun t ht => hin t ht))

/-- A flow that stays in a region also stays in the plant's domain. -/
theorem StaysIn.and_domain {m : TriggeredModel plant ι} {region : S → Prop} {k : K} {c : C}
    {s : S} (h : m.StaysIn region k c s) :
    m.StaysIn (fun s => region s ∧ plant.domain k s) k c s := by
  rintro i p hp ⟨s', t⟩ hq
  exact ⟨h i p hp (s', t) hq, (SemanticODE.evolveSemantic_domain_at_end _ _ hq).2⟩

/-- One cycle keeps an invariant that every environment move keeps and that every flow after a
decision stays in. The safety arguments of the kinds are this rule with named obligations. -/
theorem step_of_staysIn (m : TriggeredModel plant ι) {inv : K → C → S → Prop}
    (hEnvironment : ∀ k c s, inv k c s → ∀ k' ∈ SetM.run (m.environment k s), inv k' c s)
    (hController : ∀ k c s t, inv k c s → ∀ c' ∈ SetM.run (m.controller k c s t),
      m.StaysIn (inv k c') k c' (m.reset k c' s))
    (x : Config K C S) (hx : inv x.context x.command x.state) :
    ∀ y ∈ SetM.run (m.step x), inv y.context y.command y.state := by
  intro y hy
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_choose, true_and, mem_run_pure,
    Prod.exists] at hy
  obtain ⟨k, hk, c, hc, s, d, ⟨i, hs⟩, rfl⟩ := hy
  exact hController _ _ _ _ (hEnvironment _ _ _ hx k hk) c hc i (_, 0) ⟨rfl, rfl⟩ (s, d) hs

/-- One cycle of a model with a safety argument keeps the invariant. -/
theorem Safety.step {m : TriggeredModel plant ι} {inv : K → C → S → Prop}
    (safety : m.Safety inv) (x : Config K C S) (hx : inv x.context x.command x.state) :
    ∀ y ∈ SetM.run (m.step x), inv y.context y.command y.state :=
  m.step_of_staysIn safety.environment safety.controller x hx

/-- Every run of a model with a safety argument keeps the invariant. -/
theorem Safety.ensures {m : TriggeredModel plant ι} {inv : K → C → S → Prop}
    (safety : m.Safety inv) (x : Config K C S) (hx : inv x.context x.command x.state) :
    ∀ y ∈ SetM.run (m.program x), inv y.context y.command y.state :=
  m.program_invariant (fun x => inv x.context x.command x.state) safety.step x hx

/-- The domain can be added to the invariant of a safety argument, if the environment keeps it. -/
theorem Safety.and_domain {m : TriggeredModel plant ι} {inv : K → C → S → Prop}
    (safety : m.Safety inv)
    (hEnvironment : ∀ k s, plant.domain k s →
      ∀ k' ∈ SetM.run (m.environment k s), plant.domain k' s) :
    m.Safety (fun k c s => inv k c s ∧ plant.domain k s) where
  environment k c s h k' hk' :=
    ⟨safety.environment k c s h.1 k' hk', hEnvironment k s h.2 k' hk'⟩
  controller k c s t h c' hc' := (safety.controller k c s t h.1 c' hc').and_domain

/-- The second way: a safety argument whose invariant only admits decisions whose flow can start,
and divergence on the domain. -/
theorem Safety.verified {m : TriggeredModel plant ι}
    {inv : K → C → S → Prop} (safety : m.Safety inv)
    (hAdmissible : ∀ k c s t, inv k c s → ∀ c' ∈ SetM.run (m.controller k c s t),
      (∃ i, m.constraints i k c' (m.reset k c' s) 0) ∧ plant.domain k (m.reset k c' s))
    (hDiv : ∀ x, plant.domain x.context x.state → m.Diverges x) {pre post : Config K C S → Prop}
    (hPre : ∀ x, pre x → inv x.context x.command x.state)
    (hPost : ∀ x, inv x.context x.command x.state → post x)
    (hNontrivial : ∃ x y, pre x ∧ ¬ post y) :
    m.Verified pre post :=
  m.verified_of_diverges
    (fun x hx y hy => hPost y (safety.ensures x (hPre x hx) y hy))
    (fun x hx y hy k hk c hc => (m.flow_nonempty_iff _ _ _).mpr (hAdmissible k y.command y.state
      y.time (safety.environment _ _ _ (safety.ensures x (hPre x hx) y hy) k hk) c hc))
    hDiv hNontrivial

end TriggeredModel

/-! ## Time-triggered models -/

namespace TimeTriggeredModel

variable {K S C D : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant K S C D}

/-- A cycle given by a trajectory of the plant inside the domain and, at every time since the
decision, inside the time constraint. -/
theorem mem_step_of_evolution (m : TimeTriggeredModel plant) (x : Config K C S) {k : K} {c : C}
    (hk : k ∈ SetM.run (m.environment x.context x.state))
    (hc : c ∈ SetM.run (m.controller k x.command x.state x.time))
    {d : ℝ} (hd : 0 ≤ d) {traj : ℝ → S}
    (hEvol : IsEvolution traj (Evolvable.denotation (plant.dynamics k c)) (plant.domain k)
      (m.reset k c x.state) d)
    (hTime : ∀ t ∈ Set.Icc 0 d, m.timeConstraint k c t) :
    ⟨k, c, traj d, x.time + d⟩ ∈ SetM.run (m.step x) :=
  m.toTriggeredModel.mem_step_of_evolution x hk hc hd () hEvol fun t ht => by
    rw [m.constraints_eq]; exact hTime t ht

end TimeTriggeredModel

/-! ## Simple time-triggered models -/

namespace SimpleTimeTriggeredModel

variable {K S C D : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant K S C D}

/-- The flow, unfolded. -/
theorem flow_def (m : SimpleTimeTriggeredModel plant) (k : K) (c : C) (s : S) :
    m.flow k c s = evolve (plant.dynamics k c, timeODE)
      (fun (s, d) => d ≤ (m.period : ℝ) ∧ plant.domain k s) (s, 0) := by
  refine Set.ext fun p => ?_
  change p ∈ SetM.run (m.flow k c s) ↔ p ∈ SetM.run (evolve _ _ _)
  rw [TriggeredModel.flow_def, m.constraints_eq, m.timeConstraint_eq]
  simp only [mem_run_bind, mem_run_choose, true_and, exists_const]

/-- One cycle of a safe time-triggered model keeps the invariant. -/
theorem Safety.step {m : SimpleTimeTriggeredModel plant} {inv : K → C → S → Prop}
    (safety : m.Safety inv) (x : Config K C S) (hx : inv x.context x.command x.state) :
    ∀ y ∈ SetM.run (m.step x), inv y.context y.command y.state := by
  intro y hy
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_pure, Prod.exists] at hy
  obtain ⟨k, hk, c, hc, s, d, hs, rfl⟩ := hy
  exact safety.controller _ _ _ _ (safety.environment _ _ _ hx k hk) c hc (_, 0) ⟨rfl, rfl⟩ (s, d)
    hs

/-- Every run of a safe time-triggered model keeps the invariant. -/
theorem Safety.ensures {m : SimpleTimeTriggeredModel plant} {inv : K → C → S → Prop}
    (safety : m.Safety inv) (x : Config K C S) (hx : inv x.context x.command x.state) :
    ∀ y ∈ SetM.run (m.program x), inv y.context y.command y.state :=
  m.program_invariant (fun x => inv x.context x.command x.state) safety.step x hx

/-- Every cycle ends in the plant's domain. -/
theorem step_domain (m : SimpleTimeTriggeredModel plant) (x : Config K C S) :
    ∀ y ∈ SetM.run (m.step x), plant.domain y.context y.state := by
  intro y hy
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_pure, Prod.exists] at hy
  obtain ⟨k, _, c, _, s, d, hs, rfl⟩ := hy
  exact (SemanticODE.evolveSemantic_domain_at_end _ _ hs).2

/-- A cycle given by a trajectory of the plant that lasts at most one period. -/
theorem mem_step_of_evolution (m : SimpleTimeTriggeredModel plant) (x : Config K C S)
    {k : K} {c : C}
    (hk : k ∈ SetM.run (m.environment x.context x.state))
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
theorem hasProgress_of_evolution (m : SimpleTimeTriggeredModel plant)
    (h : ∀ k c s t, plant.domain k s →
      ∃ k' ∈ SetM.run (m.environment k s), ∃ c' ∈ SetM.run (m.controller k' c s t),
        ∃ d : ℝ, 0 < d ∧ d ≤ m.period ∧ ∃ traj : ℝ → S,
          IsEvolution traj (Evolvable.denotation (plant.dynamics k' c')) (plant.domain k')
            (m.reset k' c' s) d) :
    ∀ x, plant.domain x.context x.state → m.HasProgress x := by
  intro x hx
  obtain ⟨k, hk, c, hc, d, hd, hdPeriod, traj, hEvol⟩ := h x.context x.command x.state x.time hx
  exact ⟨_, m.mem_step_of_evolution x hk hc hd.le hdPeriod hEvol, lt_add_of_pos_right _ hd⟩

/-- Divergence from a uniform gain: from every state of the domain some run gains `δ > 0`. -/
theorem diverges_of_uniform (m : SimpleTimeTriggeredModel plant) {δ : ℝ} (hδ : 0 < δ)
    (hGain : ∀ x : Config K C S, plant.domain x.context x.state →
      ∃ y ∈ SetM.run (m.program x), x.time + δ ≤ y.time) :
    ∀ x, plant.domain x.context x.state → m.Diverges x :=
  m.toHybridModel.diverges_of_uniform m.step_domain hδ hGain

/-- A flow can start exactly where the plant's domain holds. -/
theorem flow_nonempty_iff (m : SimpleTimeTriggeredModel plant) (k : K) (c : C) (s : S) :
    (SetM.run (m.flow k c s)).Nonempty ↔ plant.domain k s := by
  rw [flow_def]
  constructor
  · rintro ⟨p, hp⟩
    exact (SemanticODE.evolveSemantic_domain_at_start _ _ hp).2
  · intro h
    refine ⟨(s, 0), SemanticODE.mem_evolveSemantic _ _ _ 0 (fun t => (s, t)) le_rfl
      ⟨rfl, fun t ht => ⟨ht.2.trans m.period.2.le, h⟩, Evolvable.zero_duration _ _,
        fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩⟩

/-- The first way: safety and readiness, proved by any method, and divergence on the domain. -/
theorem verified_of_diverges (m : SimpleTimeTriggeredModel plant)
    {pre post : Config K C S → Prop}
    (hSafe : ∀ x, pre x → ∀ y ∈ SetM.run (m.program x), post y)
    (hReady : ∀ x, pre x → ∀ y ∈ SetM.run (m.program x), m.Ready y)
    (hDiv : ∀ x, plant.domain x.context x.state → m.Diverges x)
    (hNontrivial : ∃ x y, pre x ∧ ¬ post y) : m.Verified pre post :=
  m.toHybridModel.verified_of_diverges m.step_domain hSafe hReady hDiv hNontrivial

omit [TopologicalSpace S] in
/-- The plant's domain holds along every flow, so it can be added to any region. -/
theorem _root_.CPSLib.Plant.StaysIn.and_domain {region : S → Prop} {period : PosReal}
    {k : K} {c : C} {s : S} (h : plant.StaysIn region period k c s) :
    plant.StaysIn (fun s => region s ∧ plant.domain k s) period k c s := by
  rintro p hp ⟨s', t⟩ hq
  exact ⟨h p hp (s', t) hq, (SemanticODE.evolveSemantic_domain_at_end _ _ hq).2⟩

/-- The domain can be added to the invariant of a safety argument, if the environment keeps it. -/
theorem Safety.and_domain {m : SimpleTimeTriggeredModel plant} {inv : K → C → S → Prop}
    (safety : m.Safety inv)
    (hEnvironment : ∀ k s, plant.domain k s →
      ∀ k' ∈ SetM.run (m.environment k s), plant.domain k' s) :
    m.Safety (fun k c s => inv k c s ∧ plant.domain k s) where
  environment k c s h k' hk' :=
    ⟨safety.environment k c s h.1 k' hk', hEnvironment k s h.2 k' hk'⟩
  controller k c s t h c' hc' := (safety.controller k c s t h.1 c' hc').and_domain

/-- The second way: a safety argument whose invariant only admits decisions that can be carried out,
and divergence on the domain. -/
theorem Safety.verified {m : SimpleTimeTriggeredModel plant}
    {inv : K → C → S → Prop} (safety : m.Safety inv)
    (hAdmissible : ∀ k c s t, inv k c s → ∀ c' ∈ SetM.run (m.controller k c s t),
      plant.domain k (m.reset k c' s))
    (hDiv : ∀ x, plant.domain x.context x.state → m.Diverges x) {pre post : Config K C S → Prop}
    (hPre : ∀ x, pre x → inv x.context x.command x.state)
    (hPost : ∀ x, inv x.context x.command x.state → post x)
    (hNontrivial : ∃ x y, pre x ∧ ¬ post y) :
    m.Verified pre post :=
  m.verified_of_diverges
    (fun x hx y hy => hPost y (safety.ensures x (hPre x hx) y hy))
    (fun x hx y hy k hk c hc => (m.flow_nonempty_iff _ _ _).mpr (hAdmissible k y.command y.state
      y.time (safety.environment _ _ _ (safety.ensures x (hPre x hx) y hy) k hk) c hc))
    hDiv hNontrivial

end SimpleTimeTriggeredModel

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

/-! ## Event-triggered models

The lemmas that do not mention the regions (`step_domain`, `verified_of_diverges`,
`diverges_of_uniform`, ②) are those of `TriggeredModel`, reached by dot notation. -/

namespace EventTriggeredModel

variable {K S C D E : Type} {Region : E → Type} [TopologicalSpace S] [Evolvable D S] [Nonempty E]
  {plant : Plant K S C D}

/-- The flow, unfolded: one region of every event is chosen, and the plant evolves inside all of
them and the plant's domain. -/
theorem flow_def (m : EventTriggeredModel plant Region) (k : K) (c : C) (s : S) :
    m.flow k c s = (do
      let regionOf ← choose ((e : E) → Region e)
      evolve (plant.dynamics k c, timeODE)
        (fun (s, _) => (∀ e, m.regions e (regionOf e) k s) ∧ plant.domain k s) (s, 0)) := by
  rw [TriggeredModel.flow_def, m.constraints_eq]

/-- A flow can start exactly where the plant's domain holds: the regions of every event cover it,
so the events never keep a flow from starting. -/
theorem flow_nonempty_iff (m : EventTriggeredModel plant Region) (k : K) (c : C) (s : S) :
    (SetM.run (m.flow k c s)).Nonempty ↔ plant.domain k s := by
  rw [TriggeredModel.flow_nonempty_iff, m.constraints_eq]
  exact and_iff_right_of_imp fun hs =>
    (Classical.skolem (p := fun e i => m.regions e i k s)).mp fun e => m.covers_whole e k s hs

/-- A cycle given by a trajectory of the plant inside the domain and, at every time, inside the
chosen region of every event. -/
theorem mem_step_of_evolution (m : EventTriggeredModel plant Region) (x : Config K C S) {k : K}
    {c : C} (hk : k ∈ SetM.run (m.environment x.context x.state))
    (hc : c ∈ SetM.run (m.controller k x.command x.state x.time))
    {d : ℝ} (hd : 0 ≤ d) (regionOf : (e : E) → Region e) {traj : ℝ → S}
    (hEvol : IsEvolution traj (Evolvable.denotation (plant.dynamics k c)) (plant.domain k)
      (m.reset k c x.state) d)
    (hRegions : ∀ t ∈ Set.Icc 0 d, ∀ e, m.regions e (regionOf e) k (traj t)) :
    ⟨k, c, traj d, x.time + d⟩ ∈ SetM.run (m.step x) :=
  m.toTriggeredModel.mem_step_of_evolution x hk hc hd regionOf hEvol
    (by rw [m.constraints_eq]; exact hRegions)

/-- Progress from trajectories: from every state of the domain, some environment move and some
decision admit a trajectory of positive duration inside one region of every event. -/
theorem hasProgress_of_evolution (m : EventTriggeredModel plant Region)
    (h : ∀ k c s t, plant.domain k s →
      ∃ k' ∈ SetM.run (m.environment k s), ∃ c' ∈ SetM.run (m.controller k' c s t),
        ∃ d : ℝ, 0 < d ∧ ∃ regionOf : (e : E) → Region e, ∃ traj : ℝ → S,
          IsEvolution traj (Evolvable.denotation (plant.dynamics k' c')) (plant.domain k')
            (m.reset k' c' s) d ∧
          ∀ τ ∈ Set.Icc 0 d, ∀ e, m.regions e (regionOf e) k' (traj τ)) :
    ∀ x, plant.domain x.context x.state → m.HasProgress x := by
  intro x hx
  obtain ⟨k, hk, c, hc, d, hd, regionOf, traj, hEvol, hRegions⟩ :=
    h x.context x.command x.state x.time hx
  exact ⟨_, m.mem_step_of_evolution x hk hc hd.le regionOf hEvol hRegions,
    lt_add_of_pos_right _ hd⟩

end EventTriggeredModel

/-! ## Simple event-triggered models -/

namespace SimpleEventTriggeredModel

variable {K S C D E : Type} [TopologicalSpace S] [Evolvable D S] [Nonempty E]
  {plant : Plant K S C D}

/-- The event region of an event within the domain is closed. -/
theorem events_closed (m : SimpleEventTriggeredModel plant E) (e : E) (k : K) :
    IsClosed {s | m.events e k s ∧ plant.domain k s} := by
  have h := m.regions_closed e true k
  rw [m.regions_eq] at h
  exact h

/-- The region beyond the boundary of an event within the domain is closed. -/
theorem beyond_closed (m : SimpleEventTriggeredModel plant E) (e : E) (k : K) :
    IsClosed {s | m.beyond e k s ∧ plant.domain k s} := by
  have h := m.regions_closed e false k
  rw [m.regions_eq] at h
  exact h

/-- Every state of the plant's domain lies in the event region of an event or beyond it. -/
theorem mem_events_or_beyond (m : SimpleEventTriggeredModel plant E) (e : E) {k : K} {st : S}
    (hd : plant.domain k st) : m.events e k st ∨ m.beyond e k st := by
  obtain ⟨b, hb⟩ := m.covers_whole e k st hd
  rw [m.regions_eq] at hb
  cases b
  · exact Or.inr hb
  · exact Or.inl hb

/-- Every limit point of the event region of an event within the domain lies in it. -/
theorem mem_events_of_closure (m : SimpleEventTriggeredModel plant E) (e : E) {k : K} {st : S}
    (h : st ∈ closure {s | m.events e k s ∧ plant.domain k s}) :
    m.events e k st ∧ plant.domain k st := by
  rwa [(m.events_closed e k).closure_eq] at h

/-- Every limit point of the region beyond an event within the domain lies in it. -/
theorem mem_beyond_of_closure (m : SimpleEventTriggeredModel plant E) (e : E) {k : K} {st : S}
    (h : st ∈ closure {s | m.beyond e k s ∧ plant.domain k s}) :
    m.beyond e k st ∧ plant.domain k st := by
  rwa [(m.beyond_closed e k).closure_eq] at h

/-- A state of the domain approached from outside the event region of an event lies beyond it:
the flow can resume across the boundary. This is the coverage of the closed complement, relative
to the domain, and it follows from `covers_whole` and `beyond_closed`. -/
theorem mem_beyond_of_closure_not_event (m : SimpleEventTriggeredModel plant E) (e : E) {k : K}
    {st : S} (h : st ∈ closure {s | ¬ m.events e k s ∧ plant.domain k s}) : m.beyond e k st := by
  refine (m.mem_beyond_of_closure e (closure_mono ?_ h)).1
  rintro s ⟨hne, hs⟩
  exact ⟨(m.mem_events_or_beyond e hs).resolve_left hne, hs⟩

/-- The flow, unfolded: for every event the flow stays inside its event region (`inside e`) or
along and beyond its boundary. -/
theorem flow_def (m : SimpleEventTriggeredModel plant E) (k : K) (c : C) (s : S) :
    m.flow k c s = (do
      let inside ← choose (E → Bool)
      evolve (plant.dynamics k c, timeODE)
        (fun (s, _) =>
          (∀ e, if inside e then m.events e k s else m.beyond e k s) ∧ plant.domain k s)
        (s, 0)) := by
  rw [EventTriggeredModel.flow_def, m.regions_eq]

/-- With one event, the flow runs inside the event region or along and beyond its boundary. -/
theorem flow_def_single (m : SimpleEventTriggeredModel plant Unit) (k : K) (c : C) (s : S) :
    m.flow k c s =
      (evolve (plant.dynamics k c, timeODE)
        (fun (s, _) => m.events () k s ∧ plant.domain k s) (s, 0)
      <|>
      evolve (plant.dynamics k c, timeODE)
        (fun (s, _) => m.beyond () k s ∧ plant.domain k s) (s, 0)) := by
  refine Set.ext fun p => ?_
  change p ∈ SetM.run (m.flow k c s) ↔ p ∈ SetM.run (_ <|> _)
  rw [flow_def]
  simp only [mem_run_bind, mem_run_choose, mem_run_orElse, true_and]
  constructor
  · rintro ⟨inside, h⟩
    cases hInside : inside ()
    · refine Or.inr (mem_evolve_mono _ (fun q hq => ⟨?_, hq.2⟩) h)
      have h' := hq.1 ()
      simpa only [hInside, Bool.false_eq_true, ↓reduceIte] using h'
    · refine Or.inl (mem_evolve_mono _ (fun q hq => ⟨?_, hq.2⟩) h)
      have h' := hq.1 ()
      simpa only [hInside, ↓reduceIte] using h'
  · rintro (h | h)
    · exact ⟨fun _ => true, mem_evolve_mono _ (fun _ hq => ⟨fun _ => hq.1, hq.2⟩) h⟩
    · exact ⟨fun _ => false, mem_evolve_mono _ (fun _ hq => ⟨fun _ => hq.1, hq.2⟩) h⟩

/-- A flow can start exactly where the plant's domain holds. -/
theorem flow_nonempty_iff (m : SimpleEventTriggeredModel plant E) (k : K) (c : C) (s : S) :
    (SetM.run (m.flow k c s)).Nonempty ↔ plant.domain k s :=
  m.toEventTriggeredModel.flow_nonempty_iff k c s

/-- A command issued strictly inside the event region of `e` needs no further argument for `e`. -/
theorem keepsRegion_of_inside (m : SimpleEventTriggeredModel plant E) (e : E) (k : K) (c : C)
    (s : S) (h : ¬ m.beyond e k s) : m.KeepsRegion e k c s := by
  rintro s₀ rfl s' hs'
  exact absurd (SemanticODE.evolveSemantic_domain_at_start _ _ hs').1 h

/-- One cycle of a safe event-triggered model stays inside every event region. Whatever side of
each event the flow runs on: inside the event region of `e` there is nothing to show, and along
and beyond its boundary it is a flow of the obligation of `e`. -/
theorem Safety.step {m : SimpleEventTriggeredModel plant E} (safety : m.Safety)
    (x : Config K C S) (hx : ∀ e, m.events e x.context x.state) :
    ∀ y ∈ SetM.run (m.step x), ∀ e, m.events e y.context y.state := by
  intro y hy e
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_choose, true_and, mem_run_pure,
    Prod.exists] at hy
  obtain ⟨k, hk, c, hc, s, d, ⟨inside, hs⟩, rfl⟩ := hy
  cases hInside : inside e
  · refine safety.controller _ _ _ _ (safety.environment _ _ hx k hk) c hc e _ rfl s
      (mem_evolve_of_clocked _ (fun s => m.beyond e k s ∧ plant.domain k s)
        (mem_evolve_mono _ (fun q hq => ⟨?_, hq.2⟩) hs))
    have h' := hq.1 e
    simpa only [hInside, Bool.false_eq_true, ↓reduceIte] using h'
  · have h := (SemanticODE.evolveSemantic_domain_at_end _ _ hs).1 e
    simpa only [hInside, ↓reduceIte] using h

/-- Every run of a safe event-triggered model stays inside every event region. -/
theorem Safety.ensures {m : SimpleEventTriggeredModel plant E} (safety : m.Safety)
    (x : Config K C S) (hx : ∀ e, m.events e x.context x.state) :
    ∀ y ∈ SetM.run (m.program x), ∀ e, m.events e y.context y.state :=
  m.program_invariant (fun x => ∀ e, m.events e x.context x.state) safety.step x hx

/-- A cycle given by a trajectory of the plant on one side of every event: inside its event
region (`inside e`) or along and beyond its boundary. -/
theorem mem_step_of_evolution (m : SimpleEventTriggeredModel plant E) (x : Config K C S)
    {k : K} {c : C}
    (hk : k ∈ SetM.run (m.environment x.context x.state))
    (hc : c ∈ SetM.run (m.controller k x.command x.state x.time))
    {d : ℝ} (hd : 0 ≤ d) (inside : E → Bool) {traj : ℝ → S}
    (hEvol : IsEvolution traj (Evolvable.denotation (plant.dynamics k c))
      (fun s => (∀ e, if inside e then m.events e k s else m.beyond e k s) ∧ plant.domain k s)
      (m.reset k c x.state) d) :
    ⟨k, c, traj d, x.time + d⟩ ∈ SetM.run (m.step x) := by
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_choose, true_and, mem_run_pure,
    Prod.exists]
  refine ⟨k, hk, c, hc, traj d, d, ⟨inside, ?_⟩, rfl⟩
  exact SemanticODE.mem_evolveSemantic _ _ _ d (fun t => (traj t, t)) hd
    ⟨Prod.ext hEvol.1 rfl, hEvol.2.1, hEvol.2.2, fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩

/-- Progress from trajectories: from every state of the domain, some environment move and some
decision admit a trajectory of positive duration on one side of every event. -/
theorem hasProgress_of_evolution (m : SimpleEventTriggeredModel plant E)
    (h : ∀ k c s t, plant.domain k s →
      ∃ k' ∈ SetM.run (m.environment k s), ∃ c' ∈ SetM.run (m.controller k' c s t),
        ∃ d : ℝ, 0 < d ∧ ∃ inside : E → Bool, ∃ traj : ℝ → S,
          IsEvolution traj (Evolvable.denotation (plant.dynamics k' c'))
            (fun s => (∀ e, if inside e then m.events e k' s else m.beyond e k' s) ∧
              plant.domain k' s)
            (m.reset k' c' s) d) :
    ∀ x, plant.domain x.context x.state → m.HasProgress x := by
  intro x hx
  obtain ⟨k, hk, c, hc, d, hd, inside, traj, hEvol⟩ := h x.context x.command x.state x.time hx
  exact ⟨_, m.mem_step_of_evolution x hk hc hd.le inside hEvol, lt_add_of_pos_right _ hd⟩

/-- The second way: a safety argument whose decisions keep the reset state in the plant's domain,
and divergence on the domain. The events never keep a flow from starting. -/
theorem Safety.verified {m : SimpleEventTriggeredModel plant E} (safety : m.Safety)
    (hAdmissible : ∀ k c s t, (∀ e, m.events e k s) →
      ∀ c' ∈ SetM.run (m.controller k c s t), plant.domain k (m.reset k c' s))
    (hDiv : ∀ x, plant.domain x.context x.state → m.Diverges x) {pre post : Config K C S → Prop}
    (hPre : ∀ x, pre x → ∀ e, m.events e x.context x.state)
    (hPost : ∀ x, (∀ e, m.events e x.context x.state) → post x)
    (hNontrivial : ∃ x y, pre x ∧ ¬ post y) :
    m.Verified pre post :=
  m.verified_of_diverges
    (fun x hx y hy => hPost y (safety.ensures x (hPre x hx) y hy))
    (fun x hx y hy k hk c hc => (m.flow_nonempty_iff _ _ _).mpr (hAdmissible k y.command y.state
      y.time (safety.environment _ _ (safety.ensures x (hPre x hx) y hy) k hk) c hc))
    hDiv hNontrivial

end SimpleEventTriggeredModel

/-! ## Simple time-triggered refines simple event-triggered -/

namespace SimpleTimeTriggeredModel

variable {K S C D E : Type} [TopologicalSpace S] [Evolvable D S] [Nonempty E]
  {plant : Plant K S C D}

/-- A periodic flow that stays in a region contained in every event region is an event flow. -/
theorem flow_subset_event_flow (m : SimpleTimeTriggeredModel plant)
    (e : SimpleEventTriggeredModel plant E)
    {k : K} {c : C} {s : S} {region : S → Prop}
    (hStay : plant.StaysIn region m.period k c s)
    (hRegion : ∀ s, region s → ∀ i, e.events i k s) :
    SetM.run (m.flow k c s) ⊆ SetM.run (e.flow k c s) := by
  intro p hp
  rw [m.flow_def] at hp
  rw [e.flow_def]
  simp only [mem_run_bind, mem_run_choose, true_and]
  refine ⟨fun _ => true, ?_⟩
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
  refine (mem_evolve_iff _ _ _ _).mpr ⟨d, hd, traj, ⟨hEvol.1, ?_, hEvol.2.2⟩, hEnd⟩
  intro τ hτ
  exact ⟨fun i => hRegion _ (hAlong τ hτ) i, (hEvol.2.1 τ hτ).2⟩

/-- One refinement theorem for models with and without a context: a simple time-triggered model with
a safety argument refines a simple event-triggered model over the same plant when the invariant
of that argument lies in every event region and its environment and decisions are among the event
model's. -/
theorem refines_event (m : SimpleTimeTriggeredModel plant) (e : SimpleEventTriggeredModel plant E)
    {inv : K → C → S → Prop} (safety : m.Safety inv)
    (hRegion : ∀ k c s, inv k c s → ∀ i, e.events i k s)
    (hEnvironment : ∀ k c s, inv k c s →
      SetM.run (m.environment k s) ⊆ SetM.run (e.environment k s))
    (hController : ∀ k c s t, inv k c s →
      SetM.run (m.controller k c s t) ⊆ SetM.run (e.controller k c s t))
    (hReset : ∀ k c s, m.reset k c s = e.reset k c s)
    (x : Config K C S) (hx : inv x.context x.command x.state) :
    SetM.run (m.program x) ⊆ SetM.run (e.program x) := by
  have hStep : ∀ z, (z ∈ SetM.run (e.program x) ∧ inv z.context z.command z.state) →
      ∀ w ∈ SetM.run (m.step z),
        w ∈ SetM.run (e.program x) ∧ inv w.context w.command w.state := by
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
    (fun z => z ∈ SetM.run (e.program x) ∧ inv z.context z.command z.state)
    hStep x ⟨e.mem_program_self x, hx⟩ y hy).1

end SimpleTimeTriggeredModel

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

/-- Dropping the monitor only adds decisions: the `relaxes` field of `ControllerNeeded` for a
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
