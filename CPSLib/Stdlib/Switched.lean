import CPSLib.Stdlib.ModelFacts

/-!
# Switched systems as hybrid models

The four switching mechanisms of Tan and Platzer, *Switched Systems as Hybrid Programs*
(ADHS 2021), written with the extended API. A switched system is a family of ODEs together with
a rule for which one is active. All four are a `SwitchedModel`; the rule decides who switches:

| Paper    | Here                               | Who switches                                    |
|----------|------------------------------------|-------------------------------------------------|
| `αarb`   | `Switched.arbitrary`               | the environment, freely                         |
| `αstate` | `Switched.stateDependent`          | the environment, into a mode whose domain holds |
| `αslow`  | `Switched.dwell`                   | the controller, after the dwell time `τ`        |
| `αfast`  | `Switched.periodic`                | the controller, after exactly `ζ p`             |
| `αctrl`  | a `SwitchedModel` over `commanded` | the controller                                  |

## `SwitchedModel`

The active ODE is picked by the mode `k` when the environment switches (physics forces the
switch, not a decision), and by the command `c` when the controller does. It flows inside its
evolution domain: the domain of the mode `plant.domain k` and the constraint of the decision
`constraint k c`, which may read the time since the decision and is `True` by default.

When the environment switches, the region where mode `k` may run is the plant's domain
`plant.domain k`, the paper's domain constraint `Q k`. In a switched plant the domain is this
region, not only where the physics is valid: together the domains of all modes cover the state
space, so a physical constraint such as `0 ≤ v` belongs in the precondition and the invariant,
not in the domains. The controller still decides a command `C` in every cycle, e.g. an
acceleration, so such a model is controlled state-dependent switching; the paper's `αstate` is
the case `C = Unit` (`Switched.stateDependent`).

When the controller switches, the mode is `Unit` and the command picks the ODE; the constraint
of the command is the paper's `Q p` (`Switched.commanded`, `Switched.dwell`,
`Switched.periodic`).

The paper's well-definedness conditions:
- ② no run misses a boundary of its evolution domain, which `Verified` would not notice: every
  evolution domain is closed (`closed`), so a state from which a flow enters it already lies in
  it (`SwitchedModel.domain_of_enters`), and so does a state where a flow leaves it
  (`SwitchedModel.domain_of_exits`). With an open domain a flow could approach its boundary
  without reaching it, and the model would miss the states where the real system switches.
- ③ no sliding mode is not a property of the domains: two closed domains can share a boundary
  that both dynamics push into. A run there only has zero-length cycles. That is a failure of
  `HybridModel.HasProgress`, so it shows up as a proof obligation of `Verified`.
  `SwitchedModel.hasProgress_of_evolution` takes ③ as its hypothesis, and conversely divergence
  gives ③ (`Switched.stateDependent_progress_of_diverges`), so a verified model has ③ at every
  reachable state.
- ① the domains cover the state space (`covers_whole`): every state lies in the domain of some
  mode, so the switched system is defined everywhere.

The environment keeps `environment_stays`. Staying is harmless: a flow keeps its domain up to
its last instant, so staying at a boundary only gives zero-length cycles, and time moves on by
switching. A precondition has to put the start into the domain of its mode.

## Controlled switching

Over the plant `Switched.commanded f` the controller picks the ODE. Its command, a `Switch`,
selects `f p` and records the time it was entered, so the controller, which reads the time,
knows the time since the last switch: the command carries it from one cycle
to the next, since a flow may end a cycle at any time. The plant needs no clock. A constraint
that bounds the time in an ODE reads the time since the decision, and the command records how long
the ODE had already run (`Switch.elapsed`). The paper's `αctrl` is a
`SwitchedModel (commanded f)` with the paper's `Q p` as its constraint and its own controller;
`dwell` and `periodic` (the paper's `αfast`) are two of them. Their environment is `pure k`.

## Results of the paper

Lemma 3 is `Switched.stateDependent_invariant_iff`, proved through the safety argument of
`SwitchedModel`. Theorem 7 is `Switched.dwell_invariant_iff`, proved through the same
safety argument with an invariant of the state alone.
-/

noncomputable section

namespace CPSLib

/-! ## Switched models -/

/-- The flow of a switched cycle: inside the constraint of the decision and the domain of the
mode, for any duration. A clock that starts at zero measures the duration, and the constraint may
read it. -/
def Plant.switchedFlow {K S C D : Type} [Evolvable D S] (plant : Plant K S C D)
    (constraint : K → C → S → ℝ → Prop) (k : K) (c : C) (s : S) : SetM (S × ℝ) :=
  evolve (plant.dynamics k c, timeODE) (fun (s, d) => constraint k c s d ∧ plant.domain k s)
    (s, 0)

/-- A switched model: a family of ODEs, one of which is active in every cycle. The mode picks it
when the environment switches, the command when the controller does. The active ODE flows inside
the constraint of the decision and the domain of the mode, which together must be closed, and
the domains of all modes cover the state space. By default the constraint is `True`, so the
domain of the mode alone bounds the flow, and the environment stays or switches to any mode
whose domain holds. Every cycle ends inside the domain of its mode, so staying is one of those
moves except at a start outside the domain, where the disjunct `k' = k` keeps
`environment_stays` true. -/
structure SwitchedModel {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    (plant : Plant K S C D) extends HybridModel plant where
  /-- What the command allows the chosen ODE, read on the state and on the time since the
  decision, e.g. how long it may still run. By default `True`: when the environment switches,
  the domain of the mode is the region. -/
  constraint : K → C → S → ℝ → Prop := fun _ _ _ _ => True
  /-- Every evolution domain, of the state and the time since the decision, is closed, so no run
  misses its boundary. By default `event_closed` proves it for all modes at once, or else mode by
  mode for a domain defined by cases. -/
  closed : ∀ k c, IsClosed {q : S × ℝ | constraint k c q.1 q.2 ∧ plant.domain k q.1} := by
    indexed_closed
  /-- The domains cover the state space: every state lies in the domain of some mode. -/
  covers_whole : ∀ s, ∃ k, plant.domain k s
  environment := fun k s => chooseFrom {k' | k' = k ∨ plant.domain k' s}
  environment_stays := by
    intro _ _
    first
    | exact Or.inl rfl
    | exact Set.mem_singleton _
  flow := plant.switchedFlow constraint
  /-- The flow is the switched one. -/
  flow_eq : flow = plant.switchedFlow constraint := by rfl

namespace SwitchedModel

variable {K S C D : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant K S C D}

/-- Condition ② of the paper, local progress: a trajectory of the state and the time since the
decision that lies in the evolution domain of `k` and `c` right after `t₀` already lies in it at
`t₀`, because it is closed. So the switch to `k` or `c` may happen at `t₀`, and no run waits for
an infinitesimal jump into it. -/
theorem domain_of_enters (m : SwitchedModel plant) {k : K} {c : C} {traj : ℝ → S × ℝ}
    {t₀ ε : ℝ} (hε : 0 < ε) (hcont : ContinuousOn traj (Set.Icc t₀ (t₀ + ε)))
    (hin : ∀ t ∈ Set.Ioo t₀ (t₀ + ε),
      m.constraint k c (traj t).1 (traj t).2 ∧ plant.domain k (traj t).1) :
    m.constraint k c (traj t₀).1 (traj t₀).2 ∧ plant.domain k (traj t₀).1 := by
  have hlt : t₀ < t₀ + ε := lt_add_of_pos_right t₀ hε
  have hmem : t₀ ∈ closure (Set.Ioo t₀ (t₀ + ε)) := by
    rw [closure_Ioo hlt.ne]; exact ⟨le_rfl, hlt.le⟩
  have := ((hcont t₀ ⟨le_rfl, hlt.le⟩).mono Set.Ioo_subset_Icc_self).mem_closure hmem
    (t := {q : S × ℝ | m.constraint k c q.1 q.2 ∧ plant.domain k q.1}) (fun t ht => hin t ht)
  rwa [(m.closed k c).closure_eq] at this

/-- Condition ② of the paper, local exit: a trajectory of the state and the time since the
decision that lies in the evolution domain of `k` and `c` right before `t₀` still lies in it at
`t₀`, because it is closed. So a flow can run up to the boundary where it leaves its evolution
domain, and the switch happens there. -/
theorem domain_of_exits (m : SwitchedModel plant) {k : K} {c : C} {traj : ℝ → S × ℝ}
    {t₀ ε : ℝ} (hε : 0 < ε) (hcont : ContinuousOn traj (Set.Icc (t₀ - ε) t₀))
    (hin : ∀ t ∈ Set.Ioo (t₀ - ε) t₀,
      m.constraint k c (traj t).1 (traj t).2 ∧ plant.domain k (traj t).1) :
    m.constraint k c (traj t₀).1 (traj t₀).2 ∧ plant.domain k (traj t₀).1 := by
  have hlt : t₀ - ε < t₀ := sub_lt_self t₀ hε
  have hmem : t₀ ∈ closure (Set.Ioo (t₀ - ε) t₀) := by
    rw [closure_Ioo hlt.ne]; exact ⟨hlt.le, le_rfl⟩
  have := ((hcont t₀ ⟨hlt.le, le_rfl⟩).mono Set.Ioo_subset_Icc_self).mem_closure hmem
    (t := {q : S × ℝ | m.constraint k c q.1 q.2 ∧ plant.domain k q.1}) (fun t ht => hin t ht)
  rwa [(m.closed k c).closure_eq] at this

/-- `m.StaysIn region k c s`: a flow of the ODE chosen by `k` and `c` from `s`, inside its
evolution domain, never leaves `region`. -/
def StaysIn (m : SwitchedModel plant) (region : S → Prop) (k : K) (c : C) (s : S) : Prop :=
  Ensures (evolve (plant.dynamics k c, timeODE)
      (fun (s, d) => m.constraint k c s d ∧ plant.domain k s))
    (fun (s', d) => s' = s ∧ d = 0) (fun (s', _) => region s')

/-- The safety argument of a switched model, as two named obligations: a switch of the mode
keeps the invariant (trivial when it does not read the mode), and so does every flow of the
chosen ODE inside its evolution domain. -/
structure Safety (m : SwitchedModel plant) (inv : K → C → S → Prop) : Prop where
  environment : ∀ k c s, inv k c s → ∀ k' ∈ SetM.run (m.environment k s), inv k' c s := by
    intro _ _ _ h _ _; exact h
  controller : ∀ k c s t, inv k c s → ∀ c' ∈ SetM.run (m.controller k c s t),
    m.StaysIn (inv k c') k c' (m.reset k c' s)

/-- The flow, unfolded. -/
theorem flow_def (m : SwitchedModel plant) (k : K) (c : C) (s : S) :
    m.flow k c s = evolve (plant.dynamics k c, timeODE)
      (fun (s, d) => m.constraint k c s d ∧ plant.domain k s) (s, 0) := by
  rw [m.flow_eq]
  rfl

/-- One cycle of a model with a safety argument keeps the invariant. -/
theorem Safety.step {m : SwitchedModel plant} {inv : K → C → S → Prop}
    (safety : m.Safety inv) (x : Config K C S) (hx : inv x.mode x.command x.state) :
    ∀ y ∈ SetM.run (m.step x), inv y.mode y.command y.state := by
  intro y hy
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_pure, Prod.exists] at hy
  obtain ⟨k, hk, c, hc, s, d, hs, rfl⟩ := hy
  exact safety.controller _ _ _ _ (safety.environment _ _ _ hx k hk) c hc (_, 0) ⟨rfl, rfl⟩ (s, d)
    hs

/-- A flow that stays in a region also stays in the domain of its mode. -/
theorem StaysIn.and_domain {m : SwitchedModel plant} {region : S → Prop} {k : K} {c : C} {s : S}
    (h : m.StaysIn region k c s) : m.StaysIn (fun s => region s ∧ plant.domain k s) k c s := by
  rintro p hp ⟨s', t⟩ hq
  exact ⟨h p hp (s', t) hq, (SemanticODE.evolveSemantic_domain_at_end _ _ hq).2⟩

/-- The domain of the mode can be added to the invariant of a safety argument when the environment
only switches to modes whose domain holds, as the default one does: a switch keeps it by
`hSwitch`, and a flow keeps it because it never leaves the domain. -/
theorem Safety.and_domain {m : SwitchedModel plant} {inv : K → C → S → Prop}
    (safety : m.Safety inv)
    (hSwitch : ∀ k s, plant.domain k s →
      ∀ k' ∈ SetM.run (m.environment k s), plant.domain k' s) :
    m.Safety (fun k c s => inv k c s ∧ plant.domain k s) where
  environment k c s h k' hk' :=
    ⟨safety.environment k c s h.1 k' hk', hSwitch k s h.2 k' hk'⟩
  controller k c s t h c' hc' := (safety.controller k c s t h.1 c' hc').and_domain

/-- Every run of a model with a safety argument keeps the invariant. -/
theorem Safety.ensures {m : SwitchedModel plant} {inv : K → C → S → Prop}
    (safety : m.Safety inv) (x : Config K C S) (hx : inv x.mode x.command x.state) :
    ∀ y ∈ SetM.run (m.program x), inv y.mode y.command y.state :=
  m.program_invariant (fun x => inv x.mode x.command x.state) safety.step x hx

/-- Every cycle ends in the domain of its mode. -/
theorem step_domain (m : SwitchedModel plant) (x : Config K C S) :
    ∀ y ∈ SetM.run (m.step x), plant.domain y.mode y.state := by
  intro y hy
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_pure, Prod.exists] at hy
  obtain ⟨k, _, c, _, s, d, hs, rfl⟩ := hy
  exact (SemanticODE.evolveSemantic_domain_at_end _ _ hs).2

/-- A cycle given by a trajectory of the chosen ODE inside the domain of the mode and, at every
time since the decision, inside the constraint of the decision. -/
theorem mem_step_of_evolution (m : SwitchedModel plant) (x : Config K C S) {k : K} {c : C}
    (hk : k ∈ SetM.run (m.environment x.mode x.state))
    (hc : c ∈ SetM.run (m.controller k x.command x.state x.time))
    {d : ℝ} (hd : 0 ≤ d) {traj : ℝ → S}
    (hEvol : IsEvolution traj (Evolvable.denotation (plant.dynamics k c)) (plant.domain k)
      (m.reset k c x.state) d)
    (hConstraint : ∀ t ∈ Set.Icc 0 d, m.constraint k c (traj t) t) :
    ⟨k, c, traj d, x.time + d⟩ ∈ SetM.run (m.step x) := by
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_pure, Prod.exists]
  refine ⟨k, hk, c, hc, traj d, d, ?_, rfl⟩
  exact SemanticODE.mem_evolveSemantic _ _ _ d (fun t => (traj t, t)) hd
    ⟨Prod.ext hEvol.1 rfl, fun t ht => ⟨hConstraint t ht, hEvol.2.1 t ht⟩, hEvol.2.2,
      fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩

/-- Progress from trajectories: from every state of the domain, some switch and some decision
admit a trajectory of positive duration inside the evolution domain of the chosen ODE. -/
theorem hasProgress_of_evolution (m : SwitchedModel plant)
    (h : ∀ k c s t, plant.domain k s →
      ∃ k' ∈ SetM.run (m.environment k s), ∃ c' ∈ SetM.run (m.controller k' c s t),
        ∃ d : ℝ, 0 < d ∧ ∃ traj : ℝ → S,
          IsEvolution traj (Evolvable.denotation (plant.dynamics k' c')) (plant.domain k')
            (m.reset k' c' s) d ∧ ∀ τ ∈ Set.Icc 0 d, m.constraint k' c' (traj τ) τ) :
    ∀ x, plant.domain x.mode x.state → m.HasProgress x := by
  intro x hx
  obtain ⟨k, hk, c, hc, d, hd, traj, hEvol, hConstraint⟩ := h x.mode x.command x.state x.time hx
  exact ⟨_, m.mem_step_of_evolution x hk hc hd.le hEvol hConstraint, lt_add_of_pos_right _ hd⟩

/-- Divergence from a uniform gain: from every state of the domain some run gains `δ > 0`. -/
theorem diverges_of_uniform (m : SwitchedModel plant) {δ : ℝ} (hδ : 0 < δ)
    (hGain : ∀ x : Config K C S, plant.domain x.mode x.state →
      ∃ y ∈ SetM.run (m.program x), x.time + δ ≤ y.time) :
    ∀ x, plant.domain x.mode x.state → m.Diverges x :=
  m.toHybridModel.diverges_of_uniform m.step_domain hδ hGain

/-- A flow can start exactly where the constraint of the decision, at time zero, and the domain of
the mode hold. -/
theorem flow_nonempty_iff (m : SwitchedModel plant) (k : K) (c : C) (s : S) :
    (SetM.run (m.flow k c s)).Nonempty ↔ m.constraint k c s 0 ∧ plant.domain k s := by
  rw [flow_def]
  constructor
  · rintro ⟨p, hp⟩
    exact SemanticODE.evolveSemantic_domain_at_start _
      (fun q : S × ℝ => m.constraint k c q.1 q.2 ∧ plant.domain k q.1) hp
  · intro h
    refine ⟨(s, 0), SemanticODE.mem_evolveSemantic _ _ _ 0 (fun t => (s, t)) le_rfl
      ⟨rfl, fun t ht => ?_, Evolvable.zero_duration _ _,
        fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact h

/-- Where every decision can start its flow, some cycle takes no time. -/
theorem exists_step_of_ready (m : SwitchedModel plant) {x : Config K C S}
    (hx : m.Ready x) :
    ∃ y ∈ SetM.run (m.step x), y.time = x.time ∧ plant.domain y.mode y.state := by
  obtain ⟨k, hk⟩ := m.toControlLoop.environment_total x.mode x.state
  obtain ⟨c, hc⟩ := m.controller_total k x.command x.state x.time
  have hw := (m.flow_nonempty_iff _ _ _).mp (hx k hk c hc)
  have hy := m.mem_step_of_evolution x hk hc le_rfl (traj := fun _ => m.reset k c x.state)
    ⟨rfl, fun _ _ => hw.2, Evolvable.zero_duration _ _⟩
    (fun t ht => by obtain rfl : t = 0 := le_antisymm ht.2 ht.1; exact hw.1)
  exact ⟨_, hy, add_zero _, m.step_domain x _ hy⟩

/-- The first way: safety and readiness, proved by any method, and divergence on the domain. -/
theorem verified_of_diverges (m : SwitchedModel plant)
    {pre post : Config K C S → Prop}
    (hSafe : ∀ x, pre x → ∀ y ∈ SetM.run (m.program x), post y)
    (hReady : ∀ x, pre x → ∀ y ∈ SetM.run (m.program x), m.Ready y)
    (hDiv : ∀ x, plant.domain x.mode x.state → m.Diverges x) (hPreSat : ∃ x, pre x)
    (hPostFals : ∃ x, ¬ post x) : m.Verified pre post :=
  m.toHybridModel.verified_of_diverges (fun _ hx => m.exists_step_of_ready hx) hSafe hReady hDiv
    hPreSat hPostFals

/-- The second way: a safety argument whose invariant only admits decisions whose flow can start,
in the constraint of the decision and the domain of the mode, and divergence on the domain. -/
theorem Safety.verified {m : SwitchedModel plant}
    {inv : K → C → S → Prop} (safety : m.Safety inv)
    (hAdmissible : ∀ k c s t, inv k c s → ∀ c' ∈ SetM.run (m.controller k c s t),
      m.constraint k c' (m.reset k c' s) 0 ∧ plant.domain k (m.reset k c' s))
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

end SwitchedModel

/-! ## The paper's models -/

namespace Switched

variable {P S D : Type}

/-- A larger domain admits every evolution of a smaller one. -/
theorem mem_evolve_mono {α σ : Type} [Evolvable α σ] (ode : α) {dom dom' : σ → Prop}
    (h : ∀ s, dom s → dom' s) {s s' : σ} (hs : s' ∈ SetM.run (evolve ode dom s)) :
    s' ∈ SetM.run (evolve ode dom' s) := by
  obtain ⟨d, hd, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp hs
  exact (mem_evolve_iff _ _ _ _).mpr
    ⟨d, hd, traj, ⟨hEvol.1, fun t ht => h _ (hEvol.2.1 t ht), hEvol.2.2⟩, hEnd⟩

/-! ### State-dependent and arbitrary switching -/

/-- A family of ODEs with domains as a plant, the paper's `x' = f p & Q p`: the mode is the
index of the active ODE, the ODE `f p` may only run inside `region p`, and there is no command. -/
def family (f : P → D) (region : P → S → Prop) : Plant P S Unit D where
  dynamics p _ := f p
  domain := region

/-- State-dependent switching, `(⋃ p, x' = f p & Q p)*`: in every cycle the environment stays
or switches to an ODE whose region holds, and the system follows it inside that region.
`region p` is the paper's domain constraint `Q p`, and the domain of the plant `family f region`.

The paper's program may also pick an ODE whose `Q p` fails, which ends the run at once, so the
reachable states are the same. -/
def stateDependent [TopologicalSpace S] [Evolvable D S] (f : P → D) (region : P → S → Prop)
    (closed : ∀ p, IsClosed {s | region p s}) (covers : ∀ s, ∃ p, region p s) :
    SwitchedModel (family f region) where
  closed p _ := isClosed_univ.inter ((closed p).preimage continuous_fst)
  covers_whole := covers
  controller _ _ _ _ := pure ()
  controller_total _ _ _ _ := ⟨(), rfl⟩

/-- Arbitrary switching, `(⋃ p, x' = f p)*`: in every cycle the environment picks any ODE and
the system follows it for any duration. It is state-dependent switching without regions. -/
def arbitrary [TopologicalSpace S] [Evolvable D S] [Nonempty P] (f : P → D) :
    SwitchedModel (family f (fun _ _ => True)) :=
  stateDependent f (fun _ _ => True) (fun _ => isClosed_univ)
    (fun _ => ⟨Classical.arbitrary P, trivial⟩)

variable [Evolvable D S]

/-- Lemma 3 of the paper: a predicate is an invariant of state-dependent switching iff it is an
invariant of every ODE inside its region. The `←` direction is the safety argument of
`SwitchedModel` with an invariant that ignores the mode. -/
theorem stateDependent_invariant_iff [TopologicalSpace S] (f : P → D) (region : P → S → Prop)
    (closed : ∀ p, IsClosed {s | region p s}) (covers : ∀ s, ∃ p, region p s)
    (inv : S → Prop) :
    (∀ x : Config P Unit S, inv x.state →
      ∀ y ∈ SetM.run ((stateDependent f region closed covers).program x), inv y.state) ↔
    ∀ p, Ensures (evolve (f p) (region p)) inv inv := by
  constructor
  · intro hInv p s hs s' hs'
    obtain ⟨d, hd, traj, hEvol, rfl⟩ := (mem_evolve_iff _ _ _ _).mp hs'
    let m := stateDependent f region closed covers
    let x : Config P Unit S := ⟨p, (), s, 0⟩
    have hy : (⟨p, (), traj d, 0 + d⟩ : Config P Unit S) ∈ SetM.run (m.step x) :=
      m.mem_step_of_evolution x (Or.inl rfl) rfl hd hEvol (fun _ _ => trivial)
    exact hInv x hs _ (m.mem_program_step (m.mem_program_self x) hy)
  · intro hODE x hx
    have safety : (stateDependent f region closed covers).Safety (fun _ _ s => inv s) :=
      { controller := fun k _ _ _ hs _ _ => by
          rintro ⟨s₀, d₀⟩ ⟨rfl, rfl⟩ ⟨s', d'⟩ hs'
          exact hODE k _ hs s' (mem_evolve_of_clocked _ _
            (mem_evolve_mono _ (fun _ h => h.2) hs')) }
    exact safety.ensures x hx

/-- Arbitrary switching: a predicate is an invariant iff it is an invariant of every ODE. -/
theorem arbitrary_invariant_iff [TopologicalSpace S] [Nonempty P] (f : P → D)
    (inv : S → Prop) :
    (∀ x : Config P Unit S, inv x.state →
      ∀ y ∈ SetM.run ((arbitrary f).program x), inv y.state) ↔
    ∀ p, Ensures (evolve (f p) (fun _ => True)) inv inv :=
  stateDependent_invariant_iff f _ _ _ inv

/-- Divergence gives condition ③ of the paper: if runs from `x` reach every time, then some ODE
locally progresses inside its region from the state of `x`. Before the first cycle of positive
length every cycle has length zero, which leaves the state as it is (there is no reset), so that
cycle starts at the state of `x`. The converse fails: Zeno runs and finite-time blowup satisfy ③
but do not diverge. -/
theorem stateDependent_progress_of_diverges [TopologicalSpace S] (f : P → D)
    (region : P → S → Prop) (closed : ∀ p, IsClosed {s | region p s})
    (covers : ∀ s, ∃ p, region p s) (x : Config P Unit S)
    (hDiv : (stateDependent f region closed covers).Diverges x) :
    ∃ p, ∃ d : ℝ, 0 < d ∧ ∃ traj : ℝ → S,
      IsEvolution traj (Evolvable.denotation (f p)) (region p) x.state d := by
  set m := stateDependent f region closed covers
  by_contra hNone
  -- Without ③ at `x.state`, every cycle from it has length zero, so no run gets later.
  have hStuck : ∀ y ∈ SetM.run (m.program x), y.state = x.state ∧ y.time = x.time := by
    refine m.program_invariant (fun y => y.state = x.state ∧ y.time = x.time) ?_ x ⟨rfl, rfl⟩
    rintro y ⟨hState, hTime⟩ z hz
    simp only [HybridModel.step, SwitchedModel.flow_def, mem_run_bind, mem_run_pure,
      Prod.exists] at hz
    obtain ⟨p, -, c, -, s, d, hs, rfl⟩ := hz
    obtain ⟨d', hd', traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp hs
    rcases hd'.eq_or_lt with rfl | hpos
    · have h := hEnd.symm.trans hEvol.1
      simp only [Prod.mk.injEq] at h
      exact ⟨h.1.trans hState, by simp [h.2, hTime]⟩
    · exact absurd ⟨p, d', hpos, fun t => (traj t).1,
        ⟨(congrArg Prod.fst hEvol.1).trans hState, fun t ht => (hEvol.2.1 t ht).2,
          hEvol.2.2.1⟩⟩ hNone
  obtain ⟨y, hy, hLate⟩ := hDiv 1
  linarith [(hStuck y hy).2]

/-! ### Controlled switching -/

/-- A command of controlled switching: the ODE, the time the controller switched to it, and how
long it had run at the last decision. -/
structure Switch (P : Type) where
  ode : P
  entered : ℝ
  elapsed : ℝ := 0

/-- A family of ODEs as a plant whose command picks the ODE, the paper's
`⋃ p, (?u = p; x' = f p)`. There is one mode: the controller switches. -/
def commanded (f : P → D) : Plant Unit S (Switch P) D where
  dynamics _ c := f c.ode

/-! ### Slow switching -/

/-- Slow switching with dwell time `τ`, `αr; (if (t ≥ τ) {αr}; ⋃ p, (?u = p; x' = f p, t' = 1))*`
with `αr ≡ t := 0; ⋃ p, u := p`: once `τ` has passed since the last switch, the controller may
pick any ODE and records the switch time; before that it keeps the current ODE. The paper's clock
`t` is the time since `entered`, and its initial `αr` is an initial configuration whose command
was entered at the current time. -/
def dwell [TopologicalSpace S] (f : P → D) (τ : PosReal) :
    SwitchedModel (commanded (S := S) f) where
  covers_whole _ := ⟨(), trivial⟩
  environment k _ := pure k
  controller _ c _ t :=
    if (τ : ℝ) ≤ t - c.entered then do
      let q ← choose P
      return { ode := q, entered := t }
    else
      return c
  controller_total _ c _ t := by
    by_cases h : (τ : ℝ) ≤ t - c.entered
    · refine ⟨{ ode := c.ode, entered := t }, ?_⟩
      simp only [h, ↓reduceIte, mem_run_bind]
      exact ⟨_, trivial, (mem_run_pure _ _).mpr rfl⟩
    · exact ⟨c, by simp [h]⟩

/-- Theorem 7 of the paper: a predicate of the state is an invariant of slow switching iff it is
an invariant of every ODE. The dwell time plays no role. The `←` direction is the safety argument
of `SwitchedModel` with an invariant of the state alone: the controller cannot change it. -/
theorem dwell_invariant_iff [TopologicalSpace S] (f : P → D) (τ : PosReal) (inv : S → Prop) :
    (∀ x : Config Unit (Switch P) S, inv x.state →
      ∀ y ∈ SetM.run ((dwell f τ).program x), inv y.state) ↔
    ∀ p, Ensures (evolve (f p) (fun _ => True)) inv inv := by
  constructor
  · intro hInv p s hs s' hs'
    obtain ⟨d, hd, traj, hEvol, rfl⟩ := (mem_evolve_iff _ _ _ _).mp hs'
    let x : Config Unit (Switch P) S := ⟨(), { ode := p, entered := 0 }, s, 0⟩
    have hc : x.command ∈ SetM.run ((dwell f τ).controller () x.command x.state x.time) := by
      simp [x, dwell, not_le.mpr τ.2]
    have hy := (dwell f τ).mem_step_of_evolution x rfl hc hd hEvol (fun _ _ => trivial)
    exact hInv x hs _ ((dwell f τ).mem_program_step ((dwell f τ).mem_program_self x) hy)
  · intro hODE x hx
    have safety : (dwell f τ).Safety (fun _ _ s => inv s) :=
      { controller := fun _ _ _ _ hs c _ => by
          rintro ⟨s₀, d₀⟩ ⟨rfl, rfl⟩ ⟨s', d'⟩ hs'
          exact hODE c.ode _ hs s' (mem_evolve_of_clocked _ _
            (mem_evolve_mono _ (fun _ _ => trivial) hs')) }
    exact safety.ensures x hx

/-! ### Periodic switching -/

/-- Periodic switching, the paper's `αfast`: the system follows each ODE `p` for exactly `ζ p`,
then the controller switches to `next p` and records the switch time. At every decision in
between it records how long the ODE has run, and the constraint lets the flow run only for the rest
of `ζ p`. For the paper's order `1, …, m`, take `P = Fin m` and `next p = p + 1`. The
initialisation `t := 0; u := 1` is an initial configuration whose command was entered at the
current time. -/
def periodic [TopologicalSpace S] (f : P → D) (next : P → P) (ζ : P → PosReal) :
    SwitchedModel (commanded (S := S) f) where
  constraint _ c _ d := c.elapsed + d ≤ ζ c.ode
  covers_whole _ := ⟨(), trivial⟩
  environment k _ := pure k
  controller _ c _ t :=
    if t - c.entered = ζ c.ode then
      return { ode := next c.ode, entered := t }
    else
      return { c with elapsed := t - c.entered }

end Switched

end CPSLib
