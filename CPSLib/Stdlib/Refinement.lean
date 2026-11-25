import CPSLib.Core.Semantics
import CPSLib.Core.ODE

namespace CPSLib
namespace Refinement

/-- Rule `(DR)` (Differential Refinement) -/
theorem dR [Evolvable α σ]
    {ode : α} {H₁ H₂ : σ → Prop} {pre : σ → Prop}
    (hdom : ∀ st, H₁ st → H₂ st) :
    ∀ st, pre st → SetM.run (evolve ode H₁ st) ⊆ SetM.run (evolve ode H₂ st) := by
  intro st _ final hfinal
  change final ∈
    ⋃ duration ∈ {duration : ℝ | 0 ≤ duration},
      ⋃ trajectory ∈ {trajectory : ℝ → σ |
        IsEvolution trajectory (Evolvable.denotation ode) H₁ st duration},
        {trajectory duration} at hfinal
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hfinal
  rcases hfinal with ⟨duration, hduration, trajectory, hEvolution, rfl⟩
  exact SemanticODE.mem_evolveSemantic (Evolvable.denotation ode) H₂ st
    duration trajectory hduration
    ⟨hEvolution.1, fun t ht => hdom (trajectory t) (hEvolution.2.1 t ht), hEvolution.2.2⟩

/-- Rule `(DC)` (Differential Cut as Equivalence) -/
theorem Equiv.dC [Evolvable α σ] {ode : α} {H₁ H₂ : σ → Prop} {pre : σ → Prop}
    (hcut : pre [[evolve ode H₁]] H₂) :
    ∀ st, pre st →
      SetM.run (evolve ode H₁ st) =
      SetM.run (evolve ode (fun s => H₁ s ∧ H₂ s) st) := by
  intro initial hPre
  apply Set.Subset.antisymm
  · intro final hfinal
    change final ∈
      ⋃ duration ∈ {duration : ℝ | 0 ≤ duration},
        ⋃ trajectory ∈ {trajectory : ℝ → σ |
          IsEvolution trajectory (Evolvable.denotation ode) H₁ initial duration},
          {trajectory duration} at hfinal
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hfinal
    rcases hfinal with ⟨duration, hduration, trajectory, hEvolution, rfl⟩
    have hCutAlong : ∀ t ∈ Set.Icc (0 : ℝ) duration, H₂ (trajectory t) := by
      intro t ht
      have hSubset : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) duration :=
        fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
      have hPrefix : IsEvolution trajectory (Evolvable.denotation ode) H₁ initial t :=
        ⟨hEvolution.1,
         fun u hu => hEvolution.2.1 u (hSubset hu),
         Evolvable.rest_closed ode trajectory hSubset hEvolution.2.2⟩
      exact hcut initial hPre (trajectory t)
        (SemanticODE.mem_evolveSemantic (Evolvable.denotation ode) H₁ initial t
          trajectory ht.1 hPrefix)
    exact SemanticODE.mem_evolveSemantic (Evolvable.denotation ode)
      (fun st => H₁ st ∧ H₂ st) initial duration trajectory hduration
      ⟨hEvolution.1, fun t ht => ⟨hEvolution.2.1 t ht, hCutAlong t ht⟩, hEvolution.2.2⟩
  · exact dR (pre := pre) (fun _ h => h.1) initial hPre

open Std.WP
set_option experimental.vcgen true

/-- ODE modelling time `t' = 1`. -/
@[simp] def timeODE : ℝ → ℝ := fun _t => 1

/-- Continuous dynamics `dyn_Ev` (7)-(9) of Model 1 -/
def eventFlow [Evolvable α S] (ode : U → α) (domain eventRegion complementRegion : S → Prop)
    (st : S) (u : U) : SetM (S × ℝ) := do
  let (st, t) ← evolve (ode u, timeODE) (fun (st, _) => eventRegion st ∧ domain st) (st, 0) <|>
                evolve (ode u, timeODE) (fun (st, _) => complementRegion st ∧ domain st) (st, 0)
  return (st, t)

/-- Continuous dynamics `dyn_t` (12)-(13) of Model 2 -/
def timedFlow [Evolvable α S] (ode : U → α) (domain : S → Prop) (ε : ℝ)
    (st : S) (u : U) : SetM (S × ℝ) := do
  let (st, t) ← evolve (ode u, timeODE) (fun (st, t) => t ≤ ε ∧ domain st) (st, 0)
  return (st, t)

/-- Repeat a controller and its flow a nondeterministically chosen number of times. -/
def inLoop (controller : S → SetM U) (dynamics : S → U → SetM (S × ℝ))
    (st : S) (u : U) (t : ℝ) : SetM (S × U × ℝ) := do
  let mut (st, u, t) := (st, u, t)
  let n ← choose ℕ
  for _ in [:n] do
    u ← controller st
    (st, t) ← dynamics st u
  return (st, u, t)

/-- Every endpoint of the flow from `st₀` with the clock reset to zero lies in `eventRegion`,
while the evolution is constrained by `domain` and the clock bound `ε`. -/
abbrev TimedFlowStaysInEventRegion [Evolvable α S] (ode : α) (domain eventRegion : S → Prop)
    (ε : ℝ) (st₀ : S) : Prop :=
  Ensures (evolve (ode, timeODE) (fun (st, t) => t ≤ ε ∧ domain st))
    (fun (st, t) => st = st₀ ∧ t = 0)
    (fun (st, _) => eventRegion st)

theorem dynTime_refines_dynEv_at [Evolvable α S]
    {ode : U → α} {eventRegion complementRegion domain : S → Prop} {ε : ℝ} {st : S} {u : U}
    (hCut : TimedFlowStaysInEventRegion (ode u) domain eventRegion ε st) :
    SetM.run (timedFlow ode domain ε st u) ⊆
      SetM.run (eventFlow ode domain eventRegion complementRegion st u) := by
  intro res hres
  have hCutFlow :
      SetM.run (evolve (ode u, timeODE) (fun (st, t) => t ≤ ε ∧ domain st) (st, 0)) ⊆
        SetM.run (evolve (ode u, timeODE)
          (fun (st, t) => (t ≤ ε ∧ domain st) ∧ eventRegion st) (st, 0)) :=
    (Equiv.dC hCut (st, 0) ⟨rfl, rfl⟩).subset
  have hWeakenDomain :
      SetM.run (evolve (ode u, timeODE)
        (fun (st, t) => (t ≤ ε ∧ domain st) ∧ eventRegion st) (st, 0)) ⊆
        SetM.run (evolve (ode u, timeODE) (fun (st, _) => eventRegion st ∧ domain st) (st, 0)) :=
    dR (pre := fun _ : S × ℝ => True)
      (fun _ ⟨⟨_, hD⟩, hEx⟩ => ⟨hEx, hD⟩) (st, 0) trivial
  have hChooseEvent :
      SetM.run (evolve (ode u, timeODE) (fun (st, _) => eventRegion st ∧ domain st) (st, 0)) ⊆
        SetM.run ((evolve (ode u, timeODE) (fun (st, _) => eventRegion st ∧ domain st) ∪
          evolve (ode u, timeODE) (fun (st, _) => complementRegion st ∧ domain st)) (st, 0)) :=
    fun _ hfinal => Or.inl hfinal
  apply SetM.of_wp_run_mem hres
  unfold timedFlow
  vcgen (errorOnMissingSpec := false)
  rintro ⟨st', t'⟩ hxt
  simp only [SetM.wp_pure, binderNameHint]
  have hxt_ev := hChooseEvent (hWeakenDomain (hCutFlow hxt))
  change (st', t') ∈ ⋃ yt ∈ SetM.run
    ((evolve (ode u, timeODE) (fun (st, _) => eventRegion st ∧ domain st) ∪
      evolve (ode u, timeODE) (fun (st, _) => complementRegion st ∧ domain st)) (st, 0)),
    ({(yt.1, yt.2)} : Set (S × ℝ))
  simp only [Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨(st', t'), hxt_ev, rfl⟩

private def inLoopStep {S U : Type v}
    (controller : S → SetM U) (dynamics : S → U → SetM (S × ℝ))
    (s : S × U × ℝ) : SetM (S × U × ℝ) := do
  let u ← controller s.1
  let result ← dynamics s.1 u
  return (result.1, u, result.2)

theorem forIn_append_singleton (step : σ → SetM σ) (l : List ℕ) (a : ℕ) (st : σ) :
    ForIn.forIn (l ++ [a]) st
        (fun _ s => do let s' ← step s; return ForInStep.yield s') =
      (ForIn.forIn l st
        (fun _ s => do let s' ← step s; return ForInStep.yield s') >>= step) := by
  induction l generalizing st with
  | nil => simp
  | cons hd tl _ => simp [bind_assoc]

theorem forIn_range_succ (step : σ → SetM σ) (n : ℕ) (st : σ) :
    ForIn.forIn [:(n + 1)] st
        (fun _ s => do let s' ← step s; return ForInStep.yield s') =
      (ForIn.forIn [:n] st
        (fun _ s => do let s' ← step s; return ForInStep.yield s') >>= step) := by
  have h1 : ([:(n + 1)] : Std.Legacy.Range).size = n + 1 := by simp
  have h2 : ([:n] : Std.Legacy.Range).size = n := by simp
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [h1, h2, List.range'_concat, forIn_append_singleton]

/-- Project a fixed number of loop iterations by projecting each step. -/
theorem map_forIn_range {σ τ : Type v} (project : σ → τ)
    (step : σ → SetM σ) (step' : τ → SetM τ)
    (hStep : ∀ st, project <$> step st = step' (project st)) (n : ℕ) (st : σ) :
    project <$> (ForIn.forIn [:n] st (fun _ st => do
      return ForInStep.yield (← step st))) =
    ForIn.forIn [:n] (project st) (fun _ st => do
      return ForInStep.yield (← step' st)) := by
  induction n with
  | zero =>
    rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
      List.range'_zero, List.forIn_nil, map_pure]
  | succ n ih =>
    rw [forIn_range_succ step, forIn_range_succ step', map_bind, ← ih, bind_map_left]
    simp only [hStep]

private theorem inLoop_eq_choose_forIn
    (controller : S → SetM U) (dynamics : S → U → SetM (S × ℝ))
    (st : S) (u : U) (t : ℝ) :
    inLoop controller dynamics st u t = (do
      let n ← choose ℕ
      ForIn.forIn [:n] (st, u, t) (fun _ s => do
        let s' ← inLoopStep controller dynamics s
        return ForInStep.yield s')) := by
  unfold inLoop inLoopStep
  simp only [bind_assoc, Prod.mk.eta, bind_pure, pure_bind]

private theorem inLoop_refl
    (controller : S → SetM U) (dynamics : S → U → SetM (S × ℝ))
    (st : S) (u : U) (t : ℝ) :
    (st, u, t) ∈ SetM.run (inLoop controller dynamics st u t) := by
  rw [inLoop_eq_choose_forIn]
  change (st, u, t) ∈ ⋃ n ∈ (Set.univ : Set ℕ),
    SetM.run (ForIn.forIn [:n] (st, u, t) (fun _ s => do
      let s' ← inLoopStep controller dynamics s
      return ForInStep.yield s'))
  simp only [Set.mem_iUnion, Set.mem_univ, exists_prop, true_and]
  refine ⟨0, ?_⟩
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Set.mem_singleton (st, u, t)

private theorem inLoop_mem_of_step
    {controller : S → SetM U} {dynamics : S → U → SetM (S × ℝ)}
    {st_init : S} {u_init : U} {t_init : ℝ} {s s' : S × U × ℝ}
    (hreach : s ∈ SetM.run (inLoop controller dynamics st_init u_init t_init))
    (hstep : s' ∈ SetM.run (inLoopStep controller dynamics s)) :
    s' ∈ SetM.run (inLoop controller dynamics st_init u_init t_init) := by
  rw [inLoop_eq_choose_forIn] at hreach ⊢
  change s ∈ ⋃ n ∈ (Set.univ : Set ℕ),
    SetM.run (ForIn.forIn [:n] (st_init, u_init, t_init) (fun _ s => do
      let s' ← inLoopStep controller dynamics s
      return ForInStep.yield s')) at hreach
  simp only [Set.mem_iUnion, Set.mem_univ, exists_prop, true_and] at hreach
  obtain ⟨n, hn⟩ := hreach
  change s' ∈ ⋃ m ∈ (Set.univ : Set ℕ),
    SetM.run (ForIn.forIn [:m] (st_init, u_init, t_init) (fun _ s => do
      let s' ← inLoopStep controller dynamics s
      return ForInStep.yield s'))
  simp only [Set.mem_iUnion, Set.mem_univ, exists_prop, true_and]
  refine ⟨n + 1, ?_⟩
  rw [forIn_range_succ]
  change s' ∈
    ⋃ mid ∈ SetM.run (ForIn.forIn [:n] (st_init, u_init, t_init) (fun _ s => do
      let s' ← inLoopStep controller dynamics s
      return ForInStep.yield s')),
      SetM.run (inLoopStep controller dynamics mid)
  simp only [Set.mem_iUnion]
  exact ⟨s, hn, hstep⟩

private theorem inLoop_induction
    {controller : S → SetM U} {dynamics : S → U → SetM (S × ℝ)}
    {st : S} {u : U} {t : ℝ} {P : S × U × ℝ → Prop}
    (hInit : P (st, u, t))
    (hStep : ∀ s, P s → ∀ s' ∈ SetM.run (inLoopStep controller dynamics s), P s') :
    ∀ result ∈ SetM.run (inLoop controller dynamics st u t), P result := by
  rw [← SetM.wp_iff_run, inLoop_eq_choose_forIn]
  vcgen (errorOnMissingSpec := false) invariants
    | inv1 => fun _pref _suff s => P s
  · exact hInit
  · rename_i s a clock hP
    simp only [SetM.wp_pure, binderNameHint]
    exact hStep (s, a, clock) hP

/-- A timed loop refines an event loop when the event controller accepts each timed
choice and the timed flow preserves an invariant contained in the event region. -/
theorem timedLoop_refines_eventLoop [Evolvable α S]
    {timeController eventController : S → SetM U} {ode : U → α}
    {domain eventRegion complementRegion invariant : S → Prop} {ε : ℝ}
    (st : S) (u : U) (t : ℝ) (hInitial : invariant st)
    (hRegion : ∀ st, invariant st → eventRegion st)
    (hControl : ∀ st, domain st → invariant st →
      SetM.run (timeController st) ⊆ SetM.run (eventController st))
    (hFlow : ∀ st u, domain st → invariant st → u ∈ SetM.run (timeController st) →
      TimedFlowStaysInEventRegion (ode u) domain invariant ε st) :
    SetM.run (inLoop timeController (timedFlow ode domain ε) st u t) ⊆
      SetM.run (inLoop eventController (eventFlow ode domain eventRegion complementRegion)
        st u t) := by
  intro result hRun
  let P (s : S × U × ℝ) :=
    s ∈ SetM.run (inLoop eventController (eventFlow ode domain eventRegion complementRegion)
      st u t) ∧ invariant s.1
  refine (inLoop_induction (P := P) ⟨inLoop_refl _ _ st u t, hInitial⟩ ?_ result hRun).1
  rintro ⟨s, a, clock⟩ ⟨hReach, hInvariant⟩ final hStep
  change final ∈ ⋃ a' ∈ SetM.run (timeController s),
    ⋃ xt ∈ SetM.run (timedFlow ode domain ε s a'), ({(xt.1, a', xt.2)} : Set (S × U × ℝ))
    at hStep
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hStep
  obtain ⟨a', hChoice, ⟨s', clock'⟩, hTimed, rfl⟩ := hStep
  have hEvolution := hTimed
  simp only [timedFlow, Prod.mk.eta, bind_pure] at hEvolution
  have hDomain := (SemanticODE.evolveSemantic_domain_at_start
    (Evolvable.denotation (ode a', timeODE)) _ hEvolution).2
  have hPreserve := hFlow s a' hDomain hInvariant hChoice
  have hCut : TimedFlowStaysInEventRegion (ode a') domain eventRegion ε s :=
    fun initial hStart final hEnd => hRegion final.1 (hPreserve initial hStart final hEnd)
  have hEvent := dynTime_refines_dynEv_at (complementRegion := complementRegion) hCut hTimed
  refine ⟨inLoop_mem_of_step hReach ?_, hPreserve (s, 0) ⟨rfl, rfl⟩ (s', clock') hEvolution⟩
  change (s', a', clock') ∈ ⋃ v ∈ SetM.run (eventController s),
    ⋃ xt ∈ SetM.run (eventFlow ode domain eventRegion complementRegion s v),
      ({(xt.1, v, xt.2)} : Set (S × U × ℝ))
  simp only [Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨a', hControl s hDomain hInvariant hChoice, (s', clock'), hEvent, rfl⟩

/-- Rule `([≤])` -/
theorem Ensures.of_refines [HP F σ α] [HP G σ α]
    {f : F} {g : G} {pre : σ → Prop} {post : α → Prop}
    (hg : Ensures g pre post)
    (href : ∀ st, pre st → SetM.run (HP.uncurry f st) ⊆ SetM.run (HP.uncurry g st)) :
    Ensures f pre post := by
  intro st hpre res hres
  exact hg st hpre res (href st hpre hres)

end Refinement

end CPSLib
