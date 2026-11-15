import CPSLib.Core.Semantics
import CPSLib.Core.ODE

/-!
# Hybrid program refinement

The main example is `TimeRefinesEvent.timeProg_refines_eventProg`: the
time-triggered controller refines the event-triggered controller from Section 6.
-/

namespace CPSLib

abbrev RefinesAt [HP F σ α] [HP G σ α] (f : F) (g : G) : σ → Prop :=
  fun st => SetM.run (HP.uncurry f st) ⊆ SetM.run (HP.uncurry g st)

abbrev Refines [HP F σ α] [HP G σ α]
    (f : F) (g : G) (pre : σ → Prop) : Prop :=
  ∀ st, pre st → RefinesAt f g st

abbrev EquivAt [HP F σ α] [HP G σ α] (f : F) (g : G) : σ → Prop :=
  fun st => SetM.run (HP.uncurry f st) = SetM.run (HP.uncurry g st)

abbrev Equiv [HP F σ α] [HP G σ α]
    (f : F) (g : G) (pre : σ → Prop) : Prop :=
  ∀ st, pre st → EquivAt f g st

/-- Rule `([≤])` -/
theorem Ensures.of_refines [HP F σ α] [HP G σ α]
    {f : F} {g : G} {pre : σ → Prop} {post : α → Prop}
    (hg : Ensures g pre post) (href : Refines f g pre) :
    Ensures f pre post := by
  intro st hpre res hres
  exact hg st hpre res (href st hpre hres)

/-- Rule `(≤refl)` -/
theorem Refines.refl [HP F σ α] (f : F) (pre : σ → Prop) :
    Refines f f pre := by
  intro _ _ _ hres
  exact hres

/-- Rule `(≤trans)` -/
theorem Refines.trans [HP F σ α] [HP G σ α] [HP H σ α]
    {f : F} {g : G} {h : H} {pre : σ → Prop}
    (hfg : Refines f g pre) (hgh : Refines g h pre) :
    Refines f h pre := by
  intro st hpre res hres
  exact hgh st hpre (hfg st hpre hres)

/-- Rule `(≤antisym)` -/
theorem Refines.antisymm [HP F σ α] [HP G σ α]
    {f : F} {g : G} {pre : σ → Prop}
    (hfg : Refines f g pre) (hgf : Refines g f pre) :
    Equiv f g pre := by
  intro st hpre
  exact Set.Subset.antisymm (hfg st hpre) (hgf st hpre)

/-- Rule `(DR)` (Differential Refinement) -/
theorem Refines.dR [Evolvable α σ]
    {ode : α} {H₁ H₂ : σ → Prop} {pre : σ → Prop}
    (hdom : ∀ st, H₁ st → H₂ st) :
    Refines (evolve ode H₁) (evolve ode H₂) pre := by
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
theorem Equiv.dC [Evolvable α σ]
    {ode : α} {H₁ H₂ : σ → Prop} {pre : σ → Prop}
    (hcut : Ensures (evolve ode H₁) pre H₂) :
    Equiv (evolve ode H₁) (evolve ode (fun st => H₁ st ∧ H₂ st)) pre := by
  apply Refines.antisymm
  · intro initial hPre final hfinal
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
  · exact Refines.dR (fun _ h => h.1)

/-! ## Time-triggered refinement in `do` notation (Section 6) -/

namespace TimeRefinesEvent

open CPSLib
open Std.WP
set_option experimental.vcgen true

variable {α X U : Type}

/-- ODE modelling time `t' = 1`. -/
@[simp] def time : ℝ → ℝ := fun _t => 1

/-- Discrete controller `ctrl_Ev` (6) and `ctrl_t` (11) -/
def ctrl (c : U) (guard : X → U → Prop) (x : X) : SetM U :=
  (return c) <|> (do
    let u ← choose U
    ensure (guard x u)
    return u)

/-- Continuous dynamics `dyn_Ev` (7)-(9) of Model 1 -/
def dynEv [Evolvable α X] (ode : U → α) (E complE D : X → Prop)
    (x : X) (u : U) : SetM (X × ℝ) := do
  let (x, t) ← evolve (ode u, time) (fun (x, _) => E x ∧ D x) (x, 0) <|>
    evolve (ode u, time) (fun (x, _) => complE x ∧ D x) (x, 0)
  return (x, t)

/-- Continuous dynamics `dyn_t` (12)-(13) of Model 2 -/
def dynTime [Evolvable α X] (ode : U → α) (D : X → Prop) (ε : ℝ)
    (x : X) (u : U) : SetM (X × ℝ) := do
  let (x, t) ← evolve (ode u, time) (fun (x, t) => t ≤ ε ∧ D x) (x, 0)
  return (x, t)

/-- Model 1 (`event*`) -/
def eventProg [Evolvable α X] (c : U) (Safe : X → U → Prop)
    (ode : U → α) (E complE D : X → Prop) (x : X) (u : U) (t : ℝ) :
    SetM (X × U × ℝ) := do
  let mut (x, u, t) := (x, u, t)
  let n ← choose ℕ
  for _ in [:n] do
    u ← ctrl c Safe x
    (x, t) ← dynEv ode E complE D x u
  return (x, u, t)

/-- Model 2 (`time*`) -/
def timeProg [Evolvable α X] (c : U) (Safe_ε : X → U → Prop)
    (ode : U → α) (D : X → Prop) (ε : ℝ) (x : X) (u : U) (t : ℝ) :
    SetM (X × U × ℝ) := do
  let mut (x, u, t) := (x, u, t)
  let n ← choose ℕ
  for _ in [:n] do
    u ← ctrl c Safe_ε x
    (x, t) ← dynTime ode D ε x u
  return (x, u, t)

/-! ### Supporting lemmas -/

/-- Discrete controller refinement `(ctrl_t ≤ ctrl_Ev)`. -/
theorem ctrl_refines
    {c : U} {Safe Safe_ε : X → U → Prop} {Γ E : X → Prop}
    (hGoal1 : ∀ x u, Γ x → E x → Safe_ε x u → Safe x u) :
    Refines (ctrl c Safe_ε) (ctrl c Safe) (fun x => Γ x ∧ E x) := by
  intro x ⟨hΓ, hE⟩ u0 hu0
  change u0 ∈ SetM.run (ctrl c Safe_ε x) at hu0
  change u0 ∈ SetM.run (ctrl c Safe x)
  apply SetM.of_wp_run_mem hu0
  unfold ctrl
  apply SetM.wp_orElse
  · vcgen
    left
    rfl
  · vcgen
    rename_i hSafe_ε
    right
    change u ∈ ⋃ w ∈ (Set.univ : Set U),
      ⋃ _ ∈ ({z : Unit | Safe x w} : Set Unit), ({w} : Set U)
    simp only [Set.mem_iUnion, Set.mem_univ, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, exists_prop, true_and]
    exact ⟨u, (), hGoal1 x u hΓ hE hSafe_ε, rfl⟩

/-- Continuous dynamics refinement `(dyn_t ≤ dyn_Ev)` under a differential cut. -/
theorem dynTime_refines_dynEv_of_cut [Evolvable α X]
    {ode : U → α} {Γ E complE D : X → Prop} {ε : ℝ}
    {guard : X → U → Prop}
    (hCut : ∀ x0 u, Γ x0 → E x0 → guard x0 u →
      Ensures (evolve (ode u, time) (fun (x, t) => t ≤ ε ∧ D x))
        (fun (x, t) => x = x0 ∧ t = 0)
        (fun (x, _) => E x)) :
    Refines (dynTime ode D ε) (dynEv ode E complE D)
      (fun (x, u) => Γ x ∧ E x ∧ guard x u) := by
  rintro ⟨x, u⟩ ⟨hΓ, hE, hguard⟩ res hres
  change res ∈ SetM.run (dynTime ode D ε x u) at hres
  change res ∈ SetM.run (dynEv ode E complE D x u)
  have hCutFlow : RefinesAt
      (evolve (ode u, time) (fun (x, t) => t ≤ ε ∧ D x))
      (evolve (ode u, time) (fun (x, t) => (t ≤ ε ∧ D x) ∧ E x))
      (x, 0) := by
    intro final hfinal
    exact (Equiv.dC (hCut x u hΓ hE hguard) (x, 0) ⟨rfl, rfl⟩).subset hfinal
  have hWeakenDomain : RefinesAt
      (evolve (ode u, time) (fun (x, t) => (t ≤ ε ∧ D x) ∧ E x))
      (evolve (ode u, time) (fun (x, _) => E x ∧ D x))
      (x, 0) :=
    Refines.dR (pre := fun _ : X × ℝ => True)
      (fun _ ⟨⟨_, hD⟩, hEx⟩ => ⟨hEx, hD⟩) (x, 0) trivial
  have hChooseEvent : RefinesAt
      (evolve (ode u, time) (fun (x, _) => E x ∧ D x))
      (evolve (ode u, time) (fun (x, _) => E x ∧ D x) ∪
       evolve (ode u, time) (fun (x, _) => complE x ∧ D x))
      (x, 0) :=
    fun _ hfinal => Or.inl hfinal
  apply SetM.of_wp_run_mem hres
  unfold dynTime
  vcgen (errorOnMissingSpec := false)
  rintro ⟨x', t'⟩ hxt
  simp only [SetM.wp_pure, binderNameHint]
  have hxt_ev := hChooseEvent (hWeakenDomain (hCutFlow hxt))
  change (x', t') ∈ ⋃ yt ∈ SetM.run
    ((evolve (ode u, time) (fun (x, _) => E x ∧ D x) ∪
      evolve (ode u, time) (fun (x, _) => complE x ∧ D x)) (x, 0)),
    ({(yt.1, yt.2)} : Set (X × ℝ))
  simp only [Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨(x', t'), hxt_ev, rfl⟩

/-- Single iteration of `eventProg` loop body. -/
def eventStep [Evolvable α X] (c : U) (Safe : X → U → Prop)
    (ode : U → α) (E complE D : X → Prop) (s : X × U × ℝ) :
    SetM (X × U × ℝ) := do
  let u ← ctrl c Safe s.1
  let (x, t) ← dynEv ode E complE D s.1 u
  return (x, u, t)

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

theorem eventProg_eq_choose_forIn [Evolvable α X]
    (c : U) (Safe : X → U → Prop) (ode : U → α) (E complE D : X → Prop)
    (x : X) (u : U) (t : ℝ) :
    eventProg c Safe ode E complE D x u t = (do
      let n ← choose ℕ
      ForIn.forIn [:n] (x, u, t) (fun _ s => do
        let s' ← eventStep c Safe ode E complE D s
        return ForInStep.yield s')) := by
  unfold eventProg eventStep
  simp only [bind_assoc, Prod.mk.eta, bind_pure, pure_bind]

theorem eventProg_refl [Evolvable α X]
    (c : U) (Safe : X → U → Prop) (ode : U → α) (E complE D : X → Prop)
    (x : X) (u : U) (t : ℝ) :
    (x, u, t) ∈ SetM.run (eventProg c Safe ode E complE D x u t) := by
  rw [eventProg_eq_choose_forIn]
  change (x, u, t) ∈ ⋃ n ∈ (Set.univ : Set ℕ),
    SetM.run (ForIn.forIn [:n] (x, u, t) (fun _ s => do
      let s' ← eventStep c Safe ode E complE D s
      return ForInStep.yield s'))
  simp only [Set.mem_iUnion, Set.mem_univ, exists_prop, true_and]
  refine ⟨0, ?_⟩
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Set.mem_singleton (x, u, t)

theorem eventProg_step [Evolvable α X]
    {c : U} {Safe : X → U → Prop} {ode : U → α} {E complE D : X → Prop}
    {x_init : X} {u_init : U} {t_init : ℝ}
    {x : X} {u : U} {t : ℝ} {u' : U} {x' : X} {t' : ℝ}
    (hreach : (x, u, t) ∈
      SetM.run (eventProg c Safe ode E complE D x_init u_init t_init))
    (hu' : u' ∈ SetM.run (ctrl c Safe x))
    (hdyn' : (x', t') ∈ SetM.run (dynEv ode E complE D x u')) :
    (x', u', t') ∈
      SetM.run (eventProg c Safe ode E complE D x_init u_init t_init) := by
  rw [eventProg_eq_choose_forIn] at hreach ⊢
  change (x, u, t) ∈ ⋃ n ∈ (Set.univ : Set ℕ),
    SetM.run (ForIn.forIn [:n] (x_init, u_init, t_init) (fun _ s => do
      let s' ← eventStep c Safe ode E complE D s
      return ForInStep.yield s')) at hreach
  simp only [Set.mem_iUnion, Set.mem_univ, exists_prop, true_and] at hreach
  obtain ⟨n, hn⟩ := hreach
  change (x', u', t') ∈ ⋃ m ∈ (Set.univ : Set ℕ),
    SetM.run (ForIn.forIn [:m] (x_init, u_init, t_init) (fun _ s => do
      let s' ← eventStep c Safe ode E complE D s
      return ForInStep.yield s'))
  simp only [Set.mem_iUnion, Set.mem_univ, exists_prop, true_and]
  refine ⟨n + 1, ?_⟩
  rw [forIn_range_succ]
  change (x', u', t') ∈
    ⋃ mid ∈ SetM.run (ForIn.forIn [:n] (x_init, u_init, t_init) (fun _ s => do
      let s' ← eventStep c Safe ode E complE D s
      return ForInStep.yield s')),
      SetM.run (eventStep c Safe ode E complE D mid)
  simp only [Set.mem_iUnion]
  refine ⟨(x, u, t), hn, ?_⟩
  change (x', u', t') ∈ ⋃ u_mid ∈ SetM.run (ctrl c Safe x),
    ⋃ xt_mid ∈ SetM.run (dynEv ode E complE D x u_mid),
      ({(xt_mid.1, u_mid, xt_mid.2)} : Set (X × U × ℝ))
  simp only [Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨u', hu', (x', t'), hdyn', rfl⟩

/-! ### Main refinement theorem -/

/-- Section 6 Main Refinement Theorem -/
theorem timeProg_refines_eventProg [Evolvable α X]
    {c : U} {Safe Safe_ε : X → U → Prop}
    {ode : U → α} {Γ E complE D : X → Prop} {ε : ℝ} {pre : X × U × ℝ → Prop}
    (hInv : Ensures (eventProg c Safe ode E complE D) pre
      (fun (x, _, _) => Γ x ∧ E x))
    (hGoal1 : ∀ x u, Γ x → E x → Safe_ε x u → Safe x u)
    (hGoal2 : ∀ x0, Γ x0 → E x0 →
      Ensures (evolve (ode c, time) (fun (x, t) => t ≤ ε ∧ D x))
        (fun (x, t) => x = x0 ∧ t = 0)
        (fun (x, _) => E x))
    (hGoal3 : ∀ x0 u, Γ x0 → E x0 → Safe_ε x0 u →
      Ensures (evolve (ode u, time) (fun (x, t) => t ≤ ε ∧ D x))
        (fun (x, t) => x = x0 ∧ t = 0)
        (fun (x, _) => E x)) :
    Refines (timeProg c Safe_ε ode D ε) (eventProg c Safe ode E complE D) pre := by
  rintro ⟨x_init, u_init, t_init⟩ hpre res hres
  change res ∈ SetM.run (timeProg c Safe_ε ode D ε x_init u_init t_init) at hres
  change res ∈ SetM.run (eventProg c Safe ode E complE D x_init u_init t_init)
  have hCut : ∀ x0 u, Γ x0 → E x0 → (u = c ∨ Safe_ε x0 u) →
      Ensures (evolve (ode u, time) (fun (x, t) => t ≤ ε ∧ D x))
        (fun (x, t) => x = x0 ∧ t = 0)
        (fun (x, _) => E x) := by
    rintro x0 u hΓ hE (rfl | hSafe_ε)
    · exact hGoal2 x0 hΓ hE
    · exact hGoal3 x0 u hΓ hE hSafe_ε
  have hDyn := dynTime_refines_dynEv_of_cut (complE := complE) hCut
  have hCtrl := ctrl_refines (c := c) hGoal1
  apply SetM.of_wp_run_mem hres
  unfold timeProg
  (vcgen (errorOnMissingSpec := false) invariants
    | inv1 => fun _pref _suff ⟨x, u, t⟩ =>
        (x, u, t) ∈
          SetM.run (eventProg c Safe ode E complE D x_init u_init t_init))
  · exact eventProg_refl c Safe ode E complE D x_init u_init t_init
  · assumption
  · rename_i x u t hreach
    intro u' hu' step_res hdyn'
    change step_res ∈ ⋃ xt ∈ SetM.run (dynTime ode D ε x u'),
      ({ForInStep.yield (xt.1, u', xt.2)} : Set (ForInStep (X × U × ℝ))) at hdyn'
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hdyn'
    rcases hdyn' with ⟨⟨x', t'⟩, hdyn', rfl⟩
    have hΓE : Γ x ∧ E x :=
      hInv (x_init, u_init, t_init) hpre (x, u, t) hreach
    have hu'_ev : u' ∈ SetM.run (ctrl c Safe x) :=
      hCtrl x hΓE hu'
    have hguard : u' = c ∨ Safe_ε x u' := by
      rcases hu' with hleft | hright
      · left
        exact Set.mem_singleton_iff.mp hleft
      · right
        change u' ∈ ⋃ v ∈ (Set.univ : Set U),
          ⋃ _ ∈ ({w : Unit | Safe_ε x v} : Set Unit), ({v} : Set U) at hright
        simp only [Set.mem_iUnion, Set.mem_univ, Set.mem_ofPred_eq,
          Set.mem_singleton_iff, exists_prop, true_and] at hright
        obtain ⟨v, _, hv, rfl⟩ := hright
        exact hv
    have hdyn'_ev : (x', t') ∈ SetM.run (dynEv ode E complE D x u') :=
      hDyn (x, u') ⟨hΓE.1, hΓE.2, hguard⟩ hdyn'
    exact eventProg_step hreach hu'_ev hdyn'_ev

/-! ### Explicit solutions and safety transfer -/

/-- Section 6 Refinement with Explicit Solution `S` -/
theorem timeProg_refines_eventProg_of_solution [Evolvable α X]
    {c : U} {Safe Safe_ε : X → U → Prop}
    {ode : U → α} {S : X → U → ℝ → X}
    {Γ E complE D : X → Prop} {ε : ℝ} {pre : X × U × ℝ → Prop}
    (hSol : ∀ x0 u (duration : ℝ) (trajectory : ℝ → X × ℝ),
      0 ≤ duration →
      IsEvolution trajectory (Evolvable.denotation (ode u, time))
        (fun (x, t) => t ≤ ε ∧ D x) (x0, 0) duration →
      (trajectory duration).1 = S x0 u duration ∧ (trajectory duration).2 = duration)
    (hInv : Ensures (eventProg c Safe ode E complE D) pre
      (fun (x, _, _) => Γ x ∧ E x))
    (hGoal1 : ∀ x u, Γ x → E x → Safe_ε x u → Safe x u)
    (hGoal2 : ∀ x0 t x, Γ x0 → E x0 → 0 ≤ t → t ≤ ε → x = S x0 c t → D x → E x)
    (hGoal3 : ∀ x0 u t x, Γ x0 → E x0 → Safe_ε x0 u →
      0 ≤ t → t ≤ ε → x = S x0 u t → D x → E x) :
    Refines (timeProg c Safe_ε ode D ε) (eventProg c Safe ode E complE D) pre := by
  apply timeProg_refines_eventProg hInv hGoal1
  · rintro x0 hΓ hE ⟨x_init, t_init⟩ ⟨rfl, rfl⟩ final hfinal
    apply (evolveSemantic_spec (Evolvable.denotation (ode c, time))
      (fun (x, t) => t ≤ ε ∧ D x) (x_init, 0)).le_wp ?_ final hfinal
    intro duration hdur trajectory hEvol
    obtain ⟨hSolX, hSolT⟩ := hSol x_init c duration trajectory hdur hEvol
    have hDomEnd := hEvol.2.1 duration ⟨hdur, le_rfl⟩
    exact hGoal2 x_init duration (trajectory duration).1 hΓ hE hdur
      (hSolT ▸ hDomEnd.1) hSolX hDomEnd.2
  · rintro x0 u hΓ hE hSafe_ε ⟨x_init, t_init⟩ ⟨rfl, rfl⟩ final hfinal
    apply (evolveSemantic_spec (Evolvable.denotation (ode u, time))
      (fun (x, t) => t ≤ ε ∧ D x) (x_init, 0)).le_wp ?_ final hfinal
    intro duration hdur trajectory hEvol
    obtain ⟨hSolX, hSolT⟩ := hSol x_init u duration trajectory hdur hEvol
    have hDomEnd := hEvol.2.1 duration ⟨hdur, le_rfl⟩
    exact hGoal3 x_init u duration (trajectory duration).1 hΓ hE hSafe_ε hdur
      (hSolT ▸ hDomEnd.1) hSolX hDomEnd.2

/--
Safety Transfer Corollary (Section 6.3):
Any safety property `post` proved for `eventProg` transfers immediately to `timeProg`.
-/
theorem timeProg_ensures_of_eventProg [Evolvable α X]
    {c : U} {Safe Safe_ε : X → U → Prop}
    {ode : U → α} {Γ E complE D : X → Prop} {ε : ℝ}
    {pre post : X × U × ℝ → Prop}
    (hSafeEv : Ensures (eventProg c Safe ode E complE D) pre post)
    (hInv : Ensures (eventProg c Safe ode E complE D) pre
      (fun (x, _, _) => Γ x ∧ E x))
    (hGoal1 : ∀ x u, Γ x → E x → Safe_ε x u → Safe x u)
    (hGoal2 : ∀ x0, Γ x0 → E x0 →
      Ensures (evolve (ode c, time) (fun (x, t) => t ≤ ε ∧ D x))
        (fun (x, t) => x = x0 ∧ t = 0)
        (fun (x, _) => E x))
    (hGoal3 : ∀ x0 u, Γ x0 → E x0 → Safe_ε x0 u →
      Ensures (evolve (ode u, time) (fun (x, t) => t ≤ ε ∧ D x))
        (fun (x, t) => x = x0 ∧ t = 0)
        (fun (x, _) => E x)) :
    Ensures (timeProg c Safe_ε ode D ε) pre post :=
  Ensures.of_refines hSafeEv (timeProg_refines_eventProg hInv hGoal1 hGoal2 hGoal3)

end TimeRefinesEvent

/-! ### Figure 2: Interaction Rules -/

/-- Rule `([≤])` at a state -/
theorem Box.of_refinesAt [HP F σ α] [HP G σ α]
    {f : F} {g : G} {post : α → Prop} {st : σ}
    (hg : Box g post st) (href : RefinesAt f g st) :
    Box f post st := by
  intro res hres
  exact hg res (href hres)

/-- Rule `(⟨≤⟩)` -/
theorem Diamond.of_refines [HP F σ α] [HP G σ α]
    {f : F} {g : G} {pre : σ → Prop} {post : α → Prop}
    (hf : ∀ st, pre st → Diamond f post st)
    (href : Refines f g pre) :
    ∀ st, pre st → Diamond g post st := by
  intro st hpre
  obtain ⟨res, hres, hpost⟩ := hf st hpre
  exact ⟨res, href st hpre hres, hpost⟩

/-- Rule `(⟨≤⟩)` at a state -/
theorem Diamond.of_refinesAt [HP F σ α] [HP G σ α]
    {f : F} {g : G} {post : α → Prop} {st : σ}
    (hf : Diamond f post st) (href : RefinesAt f g st) :
    Diamond g post st := by
  obtain ⟨res, hres, hpost⟩ := hf
  exact ⟨res, href hres, hpost⟩

/-! ### Figure 4: Partial Order, Choice, Assignment, Test, Composition -/

theorem Equiv.refines_left [HP F σ α] [HP G σ α]
    {f : F} {g : G} {pre : σ → Prop} (h : Equiv f g pre) :
    Refines f g pre := by
  intro st hpre res hres
  rw [← h st hpre]
  exact hres

/-- Rule `(∪r)` left branch -/
theorem Refines.union_right_left [HP F σ α] [HP G σ α]
    {f : F} {g1 g2 : G} {pre : σ → Prop}
    (h : Refines f g1 pre) :
    Refines f (g1 ∪ g2) pre := by
  intro st hpre res hres
  rw [HP.uncurry_union]
  exact Or.inl (h st hpre hres)

theorem Equiv.refines_right [HP F σ α] [HP G σ α]
    {f : F} {g : G} {pre : σ → Prop} (h : Equiv f g pre) :
    Refines g f pre := by
  intro st hpre res hres
  rw [h st hpre]
  exact hres

/-- Rule `(∪l)` -/
theorem Refines.union_left [HP F σ α] [HP G σ α]
    {f1 f2 : F} {g : G} {pre : σ → Prop}
    (h1 : Refines f1 g pre) (h2 : Refines f2 g pre) :
    Refines (f1 ∪ f2) g pre := by
  intro st hpre res hres
  rw [HP.uncurry_union] at hres
  rcases hres with hres | hres
  · exact h1 st hpre hres
  · exact h2 st hpre hres

/-- Rule `(∪r)` right branch -/
theorem Refines.union_right_right [HP F σ α] [HP G σ α]
    {f : F} {g1 g2 : G} {pre : σ → Prop}
    (h : Refines f g2 pre) :
    Refines f (g1 ∪ g2) pre := by
  intro st hpre res hres
  rw [HP.uncurry_union]
  exact Or.inr (h st hpre hres)

/-- Rule `(∪r)` disjunctive form -/
theorem Refines.union_right [HP F σ α] [HP G σ α]
    {f : F} {g1 g2 : G} {pre : σ → Prop}
    (h : ∀ st, pre st → RefinesAt f g1 st ∨ RefinesAt f g2 st) :
    Refines f (g1 ∪ g2) pre := by
  intro st hpre res hres
  rw [HP.uncurry_union]
  rcases h st hpre with h1 | h2
  · exact Or.inl (h1 hres)
  · exact Or.inr (h2 hres)

/-- Rule `(:=*)` -/
theorem Refines.assign_choose (θ : σ → α) (pre : σ → Prop) :
    Refines (fun st : σ => (pure (θ st) : SetM α)) (fun _ : σ => choose α) pre := by
  intro _ _ _ _
  trivial

/-- Rule `(?)` -/
theorem Refines.ensure
    {φ ψ : σ → Prop} {pre : σ → Prop}
    (h : ∀ st, pre st → φ st → ψ st) :
    Refines (fun st => ensure (φ st))
            (fun st => ensure (ψ st)) pre := by
  intro st hpre _ hφ
  exact h st hpre hφ

/-- Rule `(;)` -/
theorem Refines.seq
    [HP F₁ σ τ] [HP F₂ σ τ] [HP G₁ τ ρ] [HP G₂ τ ρ]
    {f1 : F₁} {f2 : F₂} {g1 : G₁} {g2 : G₂} {pre : σ → Prop}
    (hf : Refines f1 f2 pre)
    (hg : Ensures f1 pre (RefinesAt g1 g2)) :
    Refines (f1 ;; g1) (f2 ;; g2) pre := by
  intro st hpre res hres
  change res ∈ ⋃ mid ∈ SetM.run (HP.uncurry f1 st), SetM.run (HP.uncurry g1 mid) at hres
  simp only [Set.mem_iUnion] at hres
  obtain ⟨mid, hmid, hres⟩ := hres
  change res ∈ ⋃ mid ∈ SetM.run (HP.uncurry f2 st), SetM.run (HP.uncurry g2 mid)
  simp only [Set.mem_iUnion]
  exact ⟨mid, hf st hpre hmid, hg st hpre mid hmid hres⟩

/-- Alternative weaker version of `(;)` using `Ensures f2` -/
theorem Refines.seq'
    [HP F₁ σ τ] [HP F₂ σ τ] [HP G₁ τ ρ] [HP G₂ τ ρ]
    {f1 : F₁} {f2 : F₂} {g1 : G₁} {g2 : G₂} {pre : σ → Prop}
    (hf : Refines f1 f2 pre)
    (hg : Ensures f2 pre (RefinesAt g1 g2)) :
    Refines (HP.uncurry f1 >=> HP.uncurry g1)
            (HP.uncurry f2 >=> HP.uncurry g2) pre :=
  Refines.seq hf (Ensures.of_refines hg hf)

/-! ### Section 7 & Appendix B.2: Expressiveness and Equivalence Metatheorems -/

/-- Equation (14): `α ≤ β ↔ ∀ x̄, ⟨α⟩(x = x̄) → ⟨β⟩(x = x̄)` -/
theorem RefinesAt.iff_diamond_eq [HP F σ α] [HP G σ α]
    (f : F) (g : G) (st : σ) :
    RefinesAt f g st ↔
      ∀ res : α, Diamond f (fun x => x = res) st → Diamond g (fun x => x = res) st := by
  constructor
  · intro href res ⟨x, hx, hEq⟩
    exact ⟨x, href hx, hEq⟩
  · intro h res hres
    obtain ⟨x, hx, rfl⟩ := h res ⟨res, hres, rfl⟩
    exact hx

/-- Equation (15): `[α]φ ↔ α ≤ (x := *; ?φ)` -/
theorem Box.iff_refinesAt_choose_ensure [HP F σ α]
    (f : F) (post : α → Prop) (st : σ) :
    Box f post st ↔
      RefinesAt f (fun (_ : σ) => (do
        let x ← choose α
        ensure (post x)
        return x : SetM α)) st := by
  constructor
  · intro hbox res hres
    change res ∈ ⋃ x ∈ (Set.univ : Set α),
      ⋃ _ ∈ {u : Unit | post x}, ({x} : Set α)
    simp only [Set.mem_iUnion, Set.mem_univ, Set.mem_singleton_iff, exists_true_left]
    exact ⟨res, ⟨(), hbox res hres, rfl⟩⟩
  · intro href res hres
    have hmem := href hres
    change res ∈ ⋃ x ∈ (Set.univ : Set α),
      ⋃ _ ∈ {u : Unit | post x}, ({x} : Set α) at hmem
    simp only [Set.mem_iUnion, Set.mem_univ, Set.mem_singleton_iff] at hmem
    obtain ⟨x, _, ⟨_, hpost, rfl⟩⟩ := hmem
    exact hpost

/-- Lemma 4: `(∀ φ, [α]φ ↔ [β]φ) ↔ α = β` -/
theorem EquivAt.iff_forall_box [HP F σ α] [HP G σ α] (f : F) (g : G) (st : σ) :
    EquivAt f g st ↔ ∀ post : α → Prop, Box f post st ↔ Box g post st := by
  constructor
  · intro heq post
    simp only [Box.iff_run, heq]
  · intro h
    apply Set.Subset.antisymm
    · intro res hres
      exact (h (fun x => x ∈ SetM.run (HP.uncurry g st))).mpr (fun _ hx => hx) res hres
    · intro res hres
      exact (h (fun x => x ∈ SetM.run (HP.uncurry f st))).mp (fun _ hx => hx) res hres

end CPSLib
