import CPSLib.Stdlib.Triggered2

/-!
# Switched systems as hybrid models

The four switching mechanisms of Tan and Platzer, *Switched Systems as Hybrid Programs*
(ADHS 2021), written with the extended API. A switched system is a family of ODEs together with
a rule for which one is active. The rule decides who switches:

| Paper    | Here                                | Who switches                                 |
|----------|-------------------------------------|----------------------------------------------|
| `αarb`   | `Switched.arbitrary`                | the environment, freely                      |
| `αstate` | `SwitchedModel`, `stateDependent`   | the environment, into a mode whose region holds |
| `αslow`  | `Switched.dwell`                    | the controller, after the dwell time `τ`     |
| `αctrl`  | `Switched.controlled`               | the controller                               |

## State-dependent switching: `SwitchedModel`

The plant's mode `k` is the active ODE, and it belongs to the environment, as every mode does
in this API: physics forces the switch, not a decision. Each mode has a region where its
dynamics may run, and the flow stays inside it. The controller still decides a command `C` in
every cycle, e.g. an acceleration, so a `SwitchedModel` is controlled state-dependent switching;
the paper's `αstate` is the case `C = Unit` (`Switched.stateDependent`).

Two of the paper's well-definedness conditions hold by construction:
- ① the regions cover the state space (`covers`);
- ② no run is stuck at a region boundary for want of an infinitesimal jump: every region is
  closed (`closed`), so a state from which a flow enters a region already lies in it.

The third, ③ no sliding mode, is not a property of the regions: two closed regions can share a
boundary that both dynamics push into. A run there only has zero-length cycles. That is a
failure of `HybridModel.HasProgress`, so it shows up as a proof obligation of `Verified`.

The environment keeps `environment_stays`. Staying is harmless: a flow keeps its region up to
its last instant, so staying at a boundary only gives zero-length cycles, and time moves on by
switching. A precondition has to put the start into the region of its mode.

## Controlled switching

`Switched.controlled` lets the controller pick the ODE, so the index is part of the command. A
clock in the plant state measures the time since the controller last reset it; unlike the clock
of a `TimedModel` it survives the cycle. `dwell` and `periodic` (the paper's `αfast`) are
instances.

## Results of the paper

Lemma 3 is `Switched.stateDependent_invariant_iff`, proved through the safety argument of
`SwitchedModel`. Theorem 7 is `Switched.dwell_invariant_iff`, proved through
`Switched.controlled_invariant`.
-/

namespace CPSLib.Next

open CPSLib CPSLib.Refinement

/-! ## State-dependent switching -/

/-- The flow of a state-dependent cycle: inside the region of the mode and the plant's domain,
for any duration. A clock that starts at zero measures the duration. -/
def Plant.regionFlow {K S C D : Type} [Evolvable D S] (plant : Plant K S C D)
    (region : K → S → Prop) (k : K) (c : C) (s : S) : SetM (S × ℝ) :=
  evolve (plant.dynamics k c, timeODE) (fun (s, _) => region k s ∧ plant.domain k s) (s, 0)

/-- A state-dependent switched model: the environment owns the mode, each mode `k` may only flow
inside its closed `region k`, and the regions cover the state space. By default the environment
stays or switches to any mode whose region holds. Every cycle ends inside the region of its
mode, so staying is one of those moves except at a start outside the region, where the disjunct
`k' = k` keeps `environment_stays` true. A custom environment may only switch into regions that
hold (`environment_switches`). -/
structure SwitchedModel {K S C D : Type} [TopologicalSpace S] [Evolvable D S]
    (plant : Plant K S C D) extends HybridModel plant where
  region : K → S → Prop
  /-- Every region is closed, so no run waits for an infinitesimal jump into a region. -/
  closed : ∀ k, IsClosed {s | region k s} := by intro _; event_closed
  /-- Some region holds everywhere, so no state is without dynamics. -/
  covers : ∀ s, ∃ k, region k s
  environment := fun k s => chooseFrom {k' | k' = k ∨ region k' s}
  environment_stays := by
    intro _ _
    first
    | exact Or.inl rfl
    | exact Set.mem_singleton _
  /-- Inside the region of the mode, the environment only switches to modes whose region holds.
  Outside it, which only a start can be, it is unconstrained: a flow there cannot start. -/
  environment_switches : ∀ k s, region k s → ∀ k' ∈ SetM.run (environment k s), region k' s := by
    intro _ _ hk _ h
    first
    | (obtain rfl | h := (h : _ ∨ _) <;> assumption)
    | (obtain rfl := Set.mem_singleton_iff.mp h; exact hk)
  flow := plant.regionFlow region
  /-- The flow is the one inside the region of the mode. -/
  flow_eq : flow = plant.regionFlow region := by rfl

namespace SwitchedModel

variable {K S C D : Type} [TopologicalSpace S] [Evolvable D S] {plant : Plant K S C D}

/-- The safety argument of a state-dependent switched model, as two named obligations: a switch
keeps the invariant (trivial when it does not read the mode), and so does every flow of the new
mode inside its region. -/
structure Safety (m : SwitchedModel plant) (inv : K → C → S → Prop) : Prop where
  environment : ∀ k c s, inv k c s → ∀ k' ∈ SetM.run (m.environment k s), inv k' c s := by
    intro _ _ _ h _ _; exact h
  controller : ∀ k c s, inv k c s → ∀ c' ∈ SetM.run (m.controller k c s),
    Ensures (evolve (plant.dynamics k c') (fun s => m.region k s ∧ plant.domain k s))
      (fun s' => s' = m.reset k c' s) (inv k c')

/-- The flow, unfolded. -/
theorem flow_def (m : SwitchedModel plant) (k : K) (c : C) (s : S) :
    m.flow k c s = evolve (plant.dynamics k c, timeODE)
      (fun (s, _) => m.region k s ∧ plant.domain k s) (s, 0) := by
  rw [m.flow_eq]
  rfl

/-- One cycle of a model with a safety argument keeps the invariant. -/
theorem Safety.step {m : SwitchedModel plant} {inv : K → C → S → Prop}
    (safety : m.Safety inv) (x : Config K C S) (hx : inv x.mode x.command x.state) :
    ∀ y ∈ SetM.run (m.step x), inv y.mode y.command y.state := by
  intro y hy
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_pure, Prod.exists] at hy
  obtain ⟨k, hk, c, hc, s, d, hs, rfl⟩ := hy
  exact safety.controller _ _ _ (safety.environment _ _ _ hx k hk) c hc _ rfl s
    (mem_evolve_of_clocked _ (fun s => m.region k s ∧ plant.domain k s) hs)

/-- The region of the mode can be added to the invariant of a safety argument: a switch keeps it by
`environment_switches`, and a flow keeps it because it never leaves the region. -/
theorem Safety.and_region {m : SwitchedModel plant} {inv : K → C → S → Prop}
    (safety : m.Safety inv) : m.Safety (fun k c s => inv k c s ∧ m.region k s) where
  environment k c s h k' hk' :=
    ⟨safety.environment k c s h.1 k' hk', m.environment_switches k s h.2 k' hk'⟩
  controller k c s h c' hc' := (Ensures.iff_run _ _ _).mpr fun s₀ hs₀ s' hs' =>
    ⟨safety.controller k c s h.1 c' hc' s₀ hs₀ s' hs',
      (SemanticODE.evolveSemantic_domain_at_end _
        (fun s => m.region k s ∧ plant.domain k s) hs').1⟩

/-- Every run of a model with a safety argument keeps the invariant. -/
theorem Safety.ensures {m : SwitchedModel plant} {inv : K → C → S → Prop}
    (safety : m.Safety inv) (x : Config K C S) (hx : inv x.mode x.command x.state) :
    ∀ y ∈ SetM.run (m.program x), inv y.mode y.command y.state :=
  m.program_invariant (fun x => inv x.mode x.command x.state) safety.step x hx

/-- Every cycle ends in the region of its mode and in the plant's domain. -/
theorem step_region (m : SwitchedModel plant) (x : Config K C S) :
    ∀ y ∈ SetM.run (m.step x), m.region y.mode y.state ∧ plant.domain y.mode y.state := by
  intro y hy
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_pure, Prod.exists] at hy
  obtain ⟨k, _, c, _, s, d, hs, rfl⟩ := hy
  exact SemanticODE.evolveSemantic_domain_at_end _
    (fun q : S × ℝ => m.region k q.1 ∧ plant.domain k q.1) hs

/-- Every cycle ends in the plant's domain. -/
theorem step_domain (m : SwitchedModel plant) (x : Config K C S) :
    ∀ y ∈ SetM.run (m.step x), plant.domain y.mode y.state :=
  fun y hy => (m.step_region x y hy).2

/-- A cycle given by a trajectory of the plant inside the region of the new mode. -/
theorem mem_step_of_evolution (m : SwitchedModel plant) (x : Config K C S) {k : K} {c : C}
    (hk : k ∈ SetM.run (m.environment x.mode x.state))
    (hc : c ∈ SetM.run (m.controller k x.command x.state))
    {d : ℝ} (hd : 0 ≤ d) {traj : ℝ → S}
    (hEvol : IsEvolution traj (Evolvable.denotation (plant.dynamics k c))
      (fun s => m.region k s ∧ plant.domain k s) (m.reset k c x.state) d) :
    ⟨k, c, traj d, x.time + d⟩ ∈ SetM.run (m.step x) := by
  simp only [HybridModel.step, flow_def, mem_run_bind, mem_run_pure, Prod.exists]
  refine ⟨k, hk, c, hc, traj d, d, ?_, rfl⟩
  exact SemanticODE.mem_evolveSemantic _ _ _ d (fun t => (traj t, t)) hd
    ⟨Prod.ext hEvol.1 rfl, hEvol.2.1, hEvol.2.2, fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩

/-- Progress from trajectories: from every state of the domain, some switch and some decision
admit a trajectory of positive duration inside the region of the new mode. -/
theorem hasProgress_of_evolution (m : SwitchedModel plant)
    (h : ∀ k c s, plant.domain k s →
      ∃ k' ∈ SetM.run (m.environment k s), ∃ c' ∈ SetM.run (m.controller k' c s),
        ∃ d : ℝ, 0 < d ∧ ∃ traj : ℝ → S,
          IsEvolution traj (Evolvable.denotation (plant.dynamics k' c'))
            (fun s => m.region k' s ∧ plant.domain k' s) (m.reset k' c' s) d) :
    ∀ x, m.HasProgress x := by
  intro x hx
  obtain ⟨k, hk, c, hc, d, hd, traj, hEvol⟩ := h x.mode x.command x.state hx
  exact ⟨_, m.mem_step_of_evolution x hk hc hd.le hEvol, lt_add_of_pos_right _ hd⟩

/-- Divergence from a uniform gain: from every state of the domain some run gains `δ > 0`. -/
theorem diverges_of_uniform (m : SwitchedModel plant) {δ : ℝ} (hδ : 0 < δ)
    (hGain : ∀ x : Config K C S, plant.domain x.mode x.state →
      ∃ y ∈ SetM.run (m.program x), x.time + δ ≤ y.time) :
    ∀ x, m.Diverges x :=
  m.toHybridModel.diverges_of_uniform m.step_domain hδ hGain

/-- A flow can start exactly where the region of the mode and the plant's domain hold. -/
theorem flow_nonempty_iff [PointEvolvable D S] (m : SwitchedModel plant) (k : K) (c : C)
    (s : S) : (SetM.run (m.flow k c s)).Nonempty ↔ m.region k s ∧ plant.domain k s := by
  rw [flow_def]
  constructor
  · rintro ⟨p, hp⟩
    exact SemanticODE.evolveSemantic_domain_at_start _
      (fun q : S × ℝ => m.region k q.1 ∧ plant.domain k q.1) hp
  · intro h
    exact ⟨(s, 0), SemanticODE.mem_evolveSemantic _ _ _ 0 (fun t => (s, t)) le_rfl
      ⟨rfl, fun _ _ => h, PointEvolvable.zero_duration _ _,
        fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩⟩

/-- Where every decision can start its flow, some cycle takes no time. -/
theorem exists_step_of_ready [PointEvolvable D S] (m : SwitchedModel plant) {x : Config K C S}
    (hx : m.Ready x) :
    ∃ y ∈ SetM.run (m.step x), y.time = x.time ∧ plant.domain y.mode y.state := by
  obtain ⟨k, hk⟩ := m.toControlLoop.environment_total x.mode x.state
  obtain ⟨c, hc⟩ := m.controller_total k x.command x.state
  have hy := m.mem_step_of_evolution x hk hc le_rfl (traj := fun _ => _)
    ⟨rfl, fun _ _ => (m.flow_nonempty_iff _ _ _).mp (hx k hk c hc),
      PointEvolvable.zero_duration _ _⟩
  exact ⟨_, hy, add_zero _, m.step_domain x _ hy⟩

/-- The first way: safety and readiness, proved by any method, and divergence on the domain. -/
theorem verified_of_diverges [PointEvolvable D S] (m : SwitchedModel plant)
    {pre post : Config K C S → Prop}
    (hSafe : ∀ x, pre x → ∀ y ∈ SetM.run (m.program x), post y)
    (hReady : ∀ x, pre x → ∀ y ∈ SetM.run (m.program x), m.Ready y)
    (hDiv : ∀ x, m.Diverges x) (hPreSat : ∃ x, pre x)
    (hPostFals : ∃ x, ¬ post x) : m.Verified pre post :=
  m.toHybridModel.verified_of_diverges (fun _ hx => m.exists_step_of_ready hx) hSafe hReady hDiv
    hPreSat hPostFals

/-- The second way: a safety argument whose invariant only admits decisions whose flow can start in
the region of the mode, and divergence on the domain. -/
theorem Safety.verified [PointEvolvable D S] {m : SwitchedModel plant}
    {inv : K → C → S → Prop} (safety : m.Safety inv)
    (hAdmissible : ∀ k c s, inv k c s → ∀ c' ∈ SetM.run (m.controller k c s),
      m.region k (m.reset k c' s) ∧ plant.domain k (m.reset k c' s))
    (hDiv : ∀ x, m.Diverges x) {pre post : Config K C S → Prop}
    (hPre : ∀ x, pre x → inv x.mode x.command x.state)
    (hPost : ∀ x, inv x.mode x.command x.state → post x) (hPreSat : ∃ x, pre x)
    (hPostFals : ∃ x, ¬ post x) :
    m.Verified pre post :=
  m.verified_of_diverges
    (fun x hx y hy => hPost y (safety.ensures x (hPre x hx) y hy))
    (fun x hx y hy k hk c hc => (m.flow_nonempty_iff _ _ _).mpr (hAdmissible k y.command y.state
      (safety.environment _ _ _ (safety.ensures x (hPre x hx) y hy) k hk) c hc))
    hDiv hPreSat hPostFals

end SwitchedModel

/-! ## The paper's models -/

namespace Switched

variable {P S D : Type}

/-- Forgetting the second half of a product evolution whose domain reads only the first. -/
theorem mem_evolve_fst {α β σ τ : Type} [Evolvable α σ] [Evolvable β τ] (odeA : α) (odeB : β)
    (dom : σ → Prop) {s s' : σ} {b b' : τ}
    (h : (s', b') ∈ SetM.run (evolve (odeA, odeB) (fun q => dom q.1) (s, b))) :
    s' ∈ SetM.run (evolve odeA dom s) := by
  obtain ⟨d, hd, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp h
  exact (mem_evolve_iff _ _ _ _).mpr ⟨d, hd, fun t => (traj t).1,
    ⟨congrArg Prod.fst hEvol.1, hEvol.2.1, hEvol.2.2.1⟩, congrArg Prod.fst hEnd⟩

/-- A larger domain admits every evolution of a smaller one. -/
theorem mem_evolve_mono {α σ : Type} [Evolvable α σ] (ode : α) {dom dom' : σ → Prop}
    (h : ∀ s, dom s → dom' s) {s s' : σ} (hs : s' ∈ SetM.run (evolve ode dom s)) :
    s' ∈ SetM.run (evolve ode dom' s) := by
  obtain ⟨d, hd, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp hs
  exact (mem_evolve_iff _ _ _ _).mpr
    ⟨d, hd, traj, ⟨hEvol.1, fun t ht => h _ (hEvol.2.1 t ht), hEvol.2.2⟩, hEnd⟩

/-- Adding a clock that starts at `c` to an evolution. -/
theorem isEvolution_clock [Evolvable D S] {ode : D} {dom : S → Prop} {s : S} {d : ℝ}
    {traj : ℝ → S} (h : IsEvolution traj (Evolvable.denotation ode) dom s d) (c : ℝ) :
    IsEvolution (fun t => (traj t, c + t)) (Evolvable.denotation (ode, timeODE))
      (fun q => dom q.1) (s, c) d :=
  ⟨Prod.ext h.1 (add_zero c), h.2.1, h.2.2,
    fun t _ => ((hasDerivAt_id t).const_add c).hasDerivWithinAt⟩

/-! ### State-dependent and arbitrary switching -/

/-- A family of ODEs as a plant: the mode is the index of the active ODE, and there is no
command. -/
def family [Evolvable D S] (f : P → D) : Plant P S Unit D where
  dynamics p _ := f p

/-- State-dependent switching, `(⋃ p, x' = f p & Q p)*`: in every cycle the environment stays
or switches to an ODE whose domain holds, and the system follows it inside that domain.

The paper's program may also pick an ODE whose domain fails, which ends the run at once, so the
reachable states are the same. -/
def stateDependent [TopologicalSpace S] [Evolvable D S] (f : P → D) (domain : P → S → Prop)
    (closed : ∀ p, IsClosed {s | domain p s}) (covers : ∀ s, ∃ p, domain p s) :
    SwitchedModel (family f) where
  region := domain
  closed := closed
  covers := covers
  controller := fun _ _ _ => pure ()
  controller_total := fun _ _ _ => ⟨(), rfl⟩

/-- Arbitrary switching, `(⋃ p, x' = f p)*`: in every cycle the environment picks any ODE and
the system follows it for any duration. It is state-dependent switching without domains. -/
def arbitrary [TopologicalSpace S] [Evolvable D S] [Nonempty P] (f : P → D) :
    SwitchedModel (family f) :=
  stateDependent f (fun _ _ => True) (fun _ => isClosed_univ)
    fun _ => ⟨Classical.arbitrary P, trivial⟩

/-- The family with a clock `t' = 1` in the state. A command `(p, t)` selects the ODE `f p` and
sets the clock to `t`. -/
def clocked [Evolvable D S] (f : P → D) : Plant Unit (S × ℝ) (P × ℝ) (D × (ℝ → ℝ)) where
  dynamics := fun _ (p, _) => (f p, timeODE)

variable [Evolvable D S]

/-- Lemma 3 of the paper: a predicate is an invariant of state-dependent switching iff it is an
invariant of every ODE inside its domain. The `←` direction is the safety argument of
`SwitchedModel` with an invariant that ignores the mode. -/
theorem stateDependent_invariant_iff [TopologicalSpace S] (f : P → D) (domain : P → S → Prop)
    (closed : ∀ p, IsClosed {s | domain p s}) (covers : ∀ s, ∃ p, domain p s)
    (inv : S → Prop) :
    (∀ x : Config P Unit S, inv x.state →
      ∀ y ∈ SetM.run ((stateDependent f domain closed covers).program x), inv y.state) ↔
    ∀ p, Ensures (evolve (f p) (domain p)) inv inv := by
  constructor
  · intro hInv p s hs s' hs'
    obtain ⟨d, hd, traj, hEvol, rfl⟩ := (mem_evolve_iff _ _ _ _).mp hs'
    let m := stateDependent f domain closed covers
    let x : Config P Unit S := ⟨p, (), s, 0⟩
    have hy : (⟨p, (), traj d, 0 + d⟩ : Config P Unit S) ∈ SetM.run (m.step x) :=
      m.mem_step_of_evolution x (Or.inl rfl) rfl hd
        ⟨hEvol.1, fun t ht => ⟨hEvol.2.1 t ht, trivial⟩, hEvol.2.2⟩
    exact hInv x hs _ (m.mem_program_step (m.mem_program_self x) hy)
  · intro hODE x hx
    have safety : (stateDependent f domain closed covers).Safety (fun _ _ s => inv s) :=
      { controller := fun k _ s hs _ _ => (Ensures.iff_run _ _ _).mpr fun s₀ hs₀ s' hs' =>
          hODE k s₀ (hs₀ ▸ hs) s' (mem_evolve_mono _ (fun _ h => h.1) hs') }
    exact safety.ensures x hx

/-- Arbitrary switching: a predicate is an invariant iff it is an invariant of every ODE. -/
theorem arbitrary_invariant_iff [TopologicalSpace S] [Nonempty P] (f : P → D)
    (inv : S → Prop) :
    (∀ x : Config P Unit S, inv x.state →
      ∀ y ∈ SetM.run ((arbitrary f).program x), inv y.state) ↔
    ∀ p, Ensures (evolve (f p) (fun _ => True)) inv inv :=
  stateDependent_invariant_iff f _ _ _ inv

/-! ### Controlled switching -/

/-- Controlled switching, `αi; (αu; ⋃ p, (?u = p; x' = f p, t' = 1 & Q p))*`: every cycle the
controller reads the state and the clock and returns a command `(p, t)`. The clock is set to
`t`, and the system follows `f p` inside `domain p`. The controller cannot change `x`, as the
paper requires: it only returns a command, and the reset writes only the clock. The paper's
initialisation `αi` is the initial configuration. -/
def controlled (f : P → D) (domain : P → S × ℝ → Prop)
    (controller : Controller Unit (S × ℝ) (P × ℝ))
    (controller_total : ∀ k c s, (SetM.run (controller k c s)).Nonempty) :
    HybridModel (clocked f) where
  controller := controller
  controller_total := controller_total
  reset := fun _ (_, t) (x, _) => (x, t)
  flow := fun _ (p, _) s => evolve ((f p, timeODE), timeODE) (fun (s, _) => domain p s) (s, 0)

/-- Whatever the controller decides, a common invariant of the clocked ODEs inside their domains
is an invariant of controlled switching, because the controller cannot change `x`. -/
theorem controlled_invariant (f : P → D) (domain : P → S × ℝ → Prop)
    (controller : Controller Unit (S × ℝ) (P × ℝ))
    (controller_total : ∀ k c s, (SetM.run (controller k c s)).Nonempty) (inv : S → Prop)
    (hODE : ∀ p, Ensures (evolve (f p, timeODE) (domain p)) (fun s => inv s.1)
      (fun s => inv s.1))
    (x : Config Unit (P × ℝ) (S × ℝ)) (hx : inv x.state.1) :
    ∀ y ∈ SetM.run ((controlled f domain controller controller_total).program x),
      inv y.state.1 := by
  refine (controlled f domain controller controller_total).program_invariant
    (fun x => inv x.state.1) ?_ x hx
  intro x hx y hy
  simp only [HybridModel.step, controlled, mem_run_bind, mem_run_pure, Prod.exists] at hy
  obtain ⟨k, -, p, t, -, s, c, d, hs, rfl⟩ := hy
  exact hODE p (x.state.1, t) hx (s, c) (mem_evolve_fst _ _ (domain p) hs)

/-! ### Slow switching -/

/-- Slow switching with dwell time `τ`, `αr; (if (t ≥ τ) {αr}; ⋃ p, (?u = p; x' = f p, t' = 1))*`
with `αr ≡ t := 0; ⋃ p, u := p`: once the clock has reached `τ`, the controller may pick any
ODE and resets the clock; before that it keeps the current ODE. The paper's initial `αr` is an
initial configuration with clock `0`. -/
def dwell (f : P → D) (τ : PosReal) : HybridModel (clocked f) :=
  controlled f (fun _ _ => True)
    (fun _ (p, _) (_, t) =>
      if (τ : ℝ) ≤ t then do
        let q ← choose P
        return (q, 0)
      else
        return (p, t))
    (fun _ (p, _) (_, t) => by
      by_cases h : (τ : ℝ) ≤ t
      · refine ⟨(p, 0), ?_⟩
        simp only [h, ↓reduceIte, mem_run_bind]
        exact ⟨p, trivial, (mem_run_pure _ _).mpr rfl⟩
      · exact ⟨(p, t), by simp [h]⟩)

/-- Theorem 7 of the paper: a predicate of `x` is an invariant of slow switching iff it is an
invariant of every ODE. The dwell time plays no role. -/
theorem dwell_invariant_iff (f : P → D) (τ : PosReal) (inv : S → Prop) :
    (∀ x : Config Unit (P × ℝ) (S × ℝ), inv x.state.1 →
      ∀ y ∈ SetM.run ((dwell f τ).program x), inv y.state.1) ↔
    ∀ p, Ensures (evolve (f p) (fun _ => True)) inv inv := by
  constructor
  · intro hInv p s hs s' hs'
    obtain ⟨d, hd, traj, hEvol, rfl⟩ := (mem_evolve_iff _ _ _ _).mp hs'
    let x : Config Unit (P × ℝ) (S × ℝ) := ⟨(), (p, 0), (s, 0), 0⟩
    have hy : (⟨(), (p, 0), (traj d, 0 + d), 0 + d⟩ : Config Unit (P × ℝ) (S × ℝ)) ∈
        SetM.run ((dwell f τ).step x) := by
      simp only [HybridModel.step, dwell, controlled, mem_run_bind, mem_run_pure, Prod.exists]
      refine ⟨(), trivial, p, 0, ?_, traj d, 0 + d, d, ?_, rfl⟩
      · simp [x, not_le.mpr τ.2]
      · exact (mem_evolve_iff _ _ _ _).mpr
          ⟨d, hd, _, isEvolution_clock (isEvolution_clock hEvol 0) 0, by simp⟩
    exact hInv x hs _ ((dwell f τ).mem_program_step ((dwell f τ).mem_program_self x) hy)
  · intro hODE
    refine controlled_invariant f _ _ _ inv ?_
    rintro p ⟨s, t⟩ hs ⟨s', t'⟩ hs'
    exact hODE p s hs s' (mem_evolve_fst _ _ (fun _ => True) hs')

/-! ### Periodic switching -/

/-- Periodic switching, the paper's `αfast`: the system follows each ODE `p` for exactly
`ζ p`, then switches to `next p` and resets the clock. For the paper's order `1, …, m`, take
`P = Fin m` and `next p = p + 1`. The initialisation `t := 0; u := 1` is an initial
configuration. -/
def periodic (f : P → D) (next : P → P) (ζ : P → PosReal) :
    HybridModel (clocked f) :=
  controlled f (fun p (_, t) => t ≤ ζ p)
    (fun _ (p, _) (_, t) =>
      if t = ζ p then
        return (next p, 0)
      else
        return (p, t))
    (fun _ (p, _) (_, t) => by
      by_cases h : t = ζ p
      · exact ⟨(next p, 0), by simp [h]⟩
      · exact ⟨(p, t), by simp [h]⟩)

end Switched

end CPSLib.Next
