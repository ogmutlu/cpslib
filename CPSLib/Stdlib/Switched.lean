import CPSLib.Stdlib.ModelFacts

/-!
# Switched systems as hybrid models

The switching mechanisms of Tan and Platzer, *Switched Systems as Hybrid Programs* (ADHS 2021),
written as example models of the extended API. A switched system is a family of ODEs together
with a rule for which one is active. In every mechanism here the command picks the active ODE;
the rule decides when it may change:

| Paper    | Here                      | Kind                     | The ODE may change             |
|----------|---------------------------|--------------------------|--------------------------------|
| `αarb`   | `Switched.arbitrary`      | `EventConstrainedModel`  | at any time                    |
| `αstate` | `Switched.stateDependent` | `EventConstrainedModel`  | into an ODE whose region holds |
| `αslow`  | `Switched.dwell`          | `TimeConstrainedModel`   | after the dwell time `τ`       |
| `αfast`  | `Switched.periodic`       | `TimeConstrainedModel`   | after exactly `ζ p`            |

## State-dependent switching

An event-constrained model with a single region (`ι = Unit`) that reads the command: the ODE the
command picks may run only inside its region, the paper's `Q p`. The flow is bounded by the region
and the plant's domain, which is where the physics is valid. The mode stays free for the
environment. The controller keeps the ODE or switches to any ODE whose region holds, so a
precondition has to put the start into the region of its command.

The paper's well-definedness conditions:
- ① the regions cover the domain (`covers_whole`): at every state of the domain some ODE's
  region holds, so the switched system is defined everywhere.
- ② no run misses a boundary of its evolution domain, which `Verified` would not notice: every
  evolution domain is closed (`closed`), so a state from which a flow enters it already lies in
  it (`ConstrainedModel.domain_of_enters`), and so does a state where a flow leaves it
  (`ConstrainedModel.domain_of_exits`).
- ③ no sliding mode is not a property of the regions: two closed regions can share a boundary
  that both dynamics push into. A run there only has zero-length cycles. That is a failure of
  `HybridModel.HasProgress`, so it shows up as a proof obligation of `Verified`.

## Time-dependent switching

Over the plant `Switched.commanded f` the command, a `Switch`, selects `f p` and records the time
it was entered, so the controller, which reads the time, knows the time since the last switch:
the command carries it from one cycle to the next, since a flow may end a cycle at any time. The
plant needs no clock. A time constraint that bounds how long an ODE runs reads the time since the
decision, and the command records how long the ODE had already run (`Switch.elapsed`).

## Results of the paper

After the models, in `Switched.Proofs`: Lemma 3 is `stateDependent_invariant_iff`, condition ③
from divergence is `stateDependent_progress_of_diverges`, and Theorem 7 is `dwell_invariant_iff`.
-/

noncomputable section

namespace CPSLib

/-! ## The paper's models -/

namespace Switched

variable {P S D : Type}

/-! ### State-dependent and arbitrary switching -/

/-- A family of ODEs as a plant whose command is the index of the active ODE, the paper's
`⋃ p, x' = f p`. -/
def family (f : P → D) : Plant Unit S P D where
  dynamics _ p := f p

/-- State-dependent switching, `(⋃ p, x' = f p & Q p)*`: in every cycle the controller keeps the
ODE or switches to one whose region holds, and the system follows it inside that region.
`region p` is the paper's domain constraint `Q p`.

The paper's program may also pick an ODE whose `Q p` fails, which ends the run at once, so the
reachable states are the same. -/
def stateDependent [TopologicalSpace S] [Evolvable D S] (f : P → D) (region : P → S → Prop)
    (closed : ∀ p, IsClosed {s | region p s}) (covers : ∀ s, ∃ p, region p s) :
    EventConstrainedModel (family (S := S) f) Unit where
  regions _ _ p s := region p s
  closed _ _ p := ((closed p).preimage continuous_fst).inter isClosed_univ
  covers_whole _ _ s _ := let ⟨p, hp⟩ := covers s; ⟨(), p, hp⟩
  controller _ p s _ := chooseFrom {p' | p' = p ∨ region p' s}
  controller_total _ p _ _ := ⟨p, Or.inl rfl⟩

/-- Arbitrary switching, `(⋃ p, x' = f p)*`: in every cycle the controller picks any ODE and the
system follows it for any duration. It is state-dependent switching without regions. -/
def arbitrary [TopologicalSpace S] [Evolvable D S] [Nonempty P] (f : P → D) :
    EventConstrainedModel (family (S := S) f) Unit :=
  stateDependent f (fun _ _ => True) (fun _ => isClosed_univ)
    (fun _ => ⟨Classical.arbitrary P, trivial⟩)

variable [Evolvable D S]

/-! ### Time-dependent switching -/

/-- A command of controlled switching: the ODE, the time the controller switched to it, and how
long it had run at the last decision. -/
structure Switch (P : Type) where
  ode : P
  entered : ℝ
  elapsed : ℝ := 0

/-- A family of ODEs as a plant whose command, a `Switch`, picks the ODE and records when it was
entered, the paper's `⋃ p, (?u = p; x' = f p)`. -/
def commanded (f : P → D) : Plant Unit S (Switch P) D where
  dynamics _ c := f c.ode

/-- Slow switching with dwell time `τ`, `αr; (if (t ≥ τ) {αr}; ⋃ p, (?u = p; x' = f p, t' = 1))*`
with `αr ≡ t := 0; ⋃ p, u := p`: once `τ` has passed since the last switch, the controller may
pick any ODE and records the switch time; before that it keeps the current ODE. The paper's clock
`t` is the time since `entered`, and its initial `αr` is an initial configuration whose command
was entered at the current time. -/
def dwell [TopologicalSpace S] (f : P → D) (τ : PosReal) :
    TimeConstrainedModel (commanded (S := S) f) where
  timeConstraint _ _ _ := True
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

/-- Periodic switching, the paper's `αfast`: the system follows each ODE `p` for exactly `ζ p`,
then the controller switches to `next p` and records the switch time. At every decision in
between it records how long the ODE has run, and the time constraint lets the flow run only for
the rest of `ζ p`. For the paper's order `1, …, m`, take `P = Fin m` and `next p = p + 1`. The
initialisation `t := 0; u := 1` is an initial configuration whose command was entered at the
current time. -/
def periodic [TopologicalSpace S] (f : P → D) (next : P → P) (ζ : P → PosReal) :
    TimeConstrainedModel (commanded (S := S) f) where
  timeConstraint _ c d := c.elapsed + d ≤ ζ c.ode
  controller _ c _ t :=
    if t - c.entered = ζ c.ode then
      return { ode := next c.ode, entered := t }
    else
      return { c with elapsed := t - c.entered }


end Switched

/-! ## The paper's results

Proved for the models above through the generic lemmas of `ConstrainedModel`. -/

namespace Switched.Proofs

variable {P S D : Type} [Evolvable D S]

/-- A larger domain admits every evolution of a smaller one. -/
theorem mem_evolve_mono {α σ : Type} [Evolvable α σ] (ode : α) {dom dom' : σ → Prop}
    (h : ∀ s, dom s → dom' s) {s s' : σ} (hs : s' ∈ SetM.run (evolve ode dom s)) :
    s' ∈ SetM.run (evolve ode dom' s) := by
  obtain ⟨d, hd, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp hs
  exact (mem_evolve_iff _ _ _ _).mpr
    ⟨d, hd, traj, ⟨hEvol.1, fun t ht => h _ (hEvol.2.1 t ht), hEvol.2.2⟩, hEnd⟩

/-- Lemma 3 of the paper: a predicate is an invariant of state-dependent switching iff it is an
invariant of every ODE inside its region. The `←` direction is a safety argument
(`ConstrainedModel.Safety`) with an invariant that ignores the ODE. -/
theorem stateDependent_invariant_iff [TopologicalSpace S] (f : P → D) (region : P → S → Prop)
    (closed : ∀ p, IsClosed {s | region p s}) (covers : ∀ s, ∃ p, region p s)
    (inv : S → Prop) :
    (∀ x : Config Unit P S, inv x.state →
      ∀ y ∈ SetM.run ((stateDependent f region closed covers).program x), inv y.state) ↔
    ∀ p, Ensures (evolve (f p) (region p)) inv inv := by
  constructor
  · intro hInv p s hs s' hs'
    obtain ⟨d, hd, traj, hEvol, rfl⟩ := (mem_evolve_iff _ _ _ _).mp hs'
    let m := stateDependent f region closed covers
    let x : Config Unit P S := ⟨(), p, s, 0⟩
    have hy : (⟨(), p, traj d, 0 + d⟩ : Config Unit P S) ∈ SetM.run (m.step x) :=
      m.toConstrainedModel.mem_step_of_evolution x rfl (Or.inl rfl) hd ()
        ⟨hEvol.1, fun _ _ => trivial, hEvol.2.2⟩ fun t ht => hEvol.2.1 t ht
    exact hInv x hs _ (m.mem_program_step (m.mem_program_self x) hy)
  · intro hODE x hx
    have safety : (stateDependent f region closed covers).Safety (fun _ _ s => inv s) :=
      { controller := fun _ _ _ _ hs c _ => by
          rintro i ⟨s₀, d₀⟩ ⟨rfl, rfl⟩ ⟨s', d'⟩ hs'
          exact hODE c _ hs s' (mem_evolve_of_clocked _ _
            (mem_evolve_mono _ (fun _ h => h.1) hs')) }
    exact safety.ensures x hx

/-- Arbitrary switching: a predicate is an invariant iff it is an invariant of every ODE. -/
theorem arbitrary_invariant_iff [TopologicalSpace S] [Nonempty P] (f : P → D)
    (inv : S → Prop) :
    (∀ x : Config Unit P S, inv x.state →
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
    (covers : ∀ s, ∃ p, region p s) (x : Config Unit P S)
    (hDiv : (stateDependent f region closed covers).Diverges x) :
    ∃ p, ∃ d : ℝ, 0 < d ∧ ∃ traj : ℝ → S,
      IsEvolution traj (Evolvable.denotation (f p)) (region p) x.state d := by
  set m := stateDependent f region closed covers
  by_contra hNone
  -- Without ③ at `x.state`, every cycle from it has length zero, so no run gets later.
  have hStuck : ∀ y ∈ SetM.run (m.program x), y.state = x.state ∧ y.time = x.time := by
    refine m.program_invariant (fun y => y.state = x.state ∧ y.time = x.time) ?_ x ⟨rfl, rfl⟩
    rintro y ⟨hState, hTime⟩ z hz
    simp only [HybridModel.step, ConstrainedModel.flow_def, mem_run_bind, mem_run_choose,
      true_and, mem_run_pure, Prod.exists] at hz
    obtain ⟨k, -, p, -, s, d, ⟨i, hs⟩, rfl⟩ := hz
    obtain ⟨d', hd', traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp hs
    rcases hd'.eq_or_lt with rfl | hpos
    · have h := hEnd.symm.trans hEvol.1
      simp only [Prod.mk.injEq] at h
      exact ⟨h.1.trans hState, by simp [h.2, hTime]⟩
    · exact absurd ⟨p, d', hpos, fun t => (traj t).1,
        ⟨(congrArg Prod.fst hEvol.1).trans hState, fun t ht => (hEvol.2.1 t ht).1,
          hEvol.2.2.1⟩⟩ hNone
  obtain ⟨y, hy, hLate⟩ := hDiv 1
  linarith [(hStuck y hy).2]

/-- Theorem 7 of the paper: a predicate of the state is an invariant of slow switching iff it is
an invariant of every ODE. The dwell time plays no role. The `←` direction is a safety argument
(`ConstrainedModel.Safety`) with an invariant of the state alone: the controller cannot change it.
-/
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
          rintro i ⟨s₀, d₀⟩ ⟨rfl, rfl⟩ ⟨s', d'⟩ hs'
          exact hODE c.ode _ hs s' (mem_evolve_of_clocked _ _
            (mem_evolve_mono _ (fun _ _ => trivial) hs')) }
    exact safety.ensures x hx

end Switched.Proofs

end CPSLib
