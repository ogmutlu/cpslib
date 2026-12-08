import CPSLib.Core.ODE
import CPSLib.Stdlib.State
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Helpers

General facts used across the standard library and the examples: membership in an evolution,
splitting an evolution at a time (`evolve_split`, `evolve_split_clocked`, and
`ODEState.evolve_split_clocked` for a state with named fields), an ODE no-crossing
rule, differential refinement (`dR`) and differential cut as an equivalence (`Equiv.dC`), closed
sets given by predicates (`isClosed_and` and the others), two derivative facts, two facts about
real functions on an interval (`le_start_of_deriv_nonpos`, `nonneg_until_zero`), lemmas about
loops over ranges in `SetM`, and finite runs of a step function (`repeatStep`, `Reach`).
-/

namespace CPSLib

open Std.WP

/-! ## Evolutions -/

/-- A state is reached by an evolution exactly when some trajectory witnesses it. -/
theorem mem_evolve_iff [Evolvable α σ] (ode : α) (dom : σ → Prop) (s s' : σ) :
    s' ∈ SetM.run (evolve ode dom s) ↔
      ∃ d : ℝ, 0 ≤ d ∧ ∃ traj : ℝ → σ,
        IsEvolution traj (Evolvable.denotation ode) dom s d ∧ traj d = s' := by
  unfold evolve evolveSemantic
  change s' ∈ ⋃ duration ∈ {duration : ℝ | 0 ≤ duration},
      ⋃ trajectory ∈ {trajectory : ℝ → σ |
        IsEvolution trajectory (Evolvable.denotation ode) dom s duration},
        {trajectory duration} ↔ _
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨d, hd, traj, htraj, rfl⟩
    exact ⟨d, hd, traj, htraj, rfl⟩
  · rintro ⟨d, hd, traj, htraj, rfl⟩
    exact ⟨d, hd, traj, htraj, rfl⟩

/-- Forgetting the clock: a clocked evolution whose domain ignores the clock is an evolution. -/
theorem mem_evolve_of_clocked {D S : Type} [Evolvable D S] (ode : D) (dom : S → Prop)
    {s s' : S} {d : ℝ}
    (h : (s', d) ∈ SetM.run (evolve (ode, timeODE) (fun p : S × ℝ => dom p.1) (s, 0))) :
    s' ∈ SetM.run (evolve ode dom s) := by
  obtain ⟨d', hd, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp h
  exact (mem_evolve_iff _ _ _ _).mpr ⟨d', hd, fun τ => (traj τ).1,
    ⟨congrArg Prod.fst hEvol.1, hEvol.2.1, hEvol.2.2.1⟩, congrArg Prod.fst hEnd⟩

/-- A larger domain admits every evolution of a smaller one. -/
theorem mem_evolve_mono {α σ : Type} [Evolvable α σ] (ode : α) {dom dom' : σ → Prop}
    (h : ∀ s, dom s → dom' s) {s s' : σ} (hs : s' ∈ SetM.run (evolve ode dom s)) :
    s' ∈ SetM.run (evolve ode dom' s) := by
  obtain ⟨d, hd, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp hs
  exact (mem_evolve_iff _ _ _ _).mpr
    ⟨d, hd, traj, ⟨hEvol.1, fun t ht => h _ (hEvol.2.1 t ht), hEvol.2.2⟩, hEnd⟩

/-- Every point along an evolution is itself a final state of the evolution. -/
theorem evolve_prefix_closed [Evolvable α σ]
    (ode : α) (domain : σ → Prop) (st : σ) (T : ℝ) (trajectory : ℝ → σ)
    (hevol : IsEvolution trajectory (Evolvable.denotation ode) domain st T) :
    ∀ t ∈ Set.Icc 0 T, trajectory t ∈ SetM.run (evolve ode domain st) := by
  intro t ht
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  exact (mem_evolve_iff _ _ _ _).mpr ⟨t, ht.1, trajectory, ⟨hevol.1,
    fun τ hτ => hevol.2.1 τ (hsub hτ), Evolvable.rest_closed ode trajectory hsub hevol.2.2⟩, rfl⟩

/--
Splitting an evolution at time `τ`: a solution of an autonomous ODE that stays in `before` up to
`τ` and in `after` from `τ` on is an evolution in `before` to its state at `τ`, followed by an
evolution in `after` from there. The second part is the solution shifted by `τ`.
-/
theorem evolve_split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ode : E → E)
    (before after : E → Prop) (s : E) (d τ : ℝ) (trajectory : ℝ → E)
    (hStart : trajectory 0 = s) (hSolves : Evolvable.denotation ode trajectory (Set.Icc 0 d))
    (hτ : τ ∈ Set.Icc 0 d)
    (hBefore : ∀ t ∈ Set.Icc 0 τ, before (trajectory t))
    (hAfter : ∀ t ∈ Set.Icc τ d, after (trajectory t)) :
    trajectory τ ∈ SetM.run (evolve ode before s) ∧
      trajectory d ∈ SetM.run (evolve ode after (trajectory τ)) := by
  refine ⟨(mem_evolve_iff _ _ _ _).mpr ⟨τ, hτ.1, trajectory, ⟨hStart, hBefore,
    Evolvable.rest_closed ode trajectory (Set.Icc_subset_Icc_right hτ.2) hSolves⟩, rfl⟩, ?_⟩
  refine (mem_evolve_iff _ _ _ _).mpr ⟨d - τ, by linarith [hτ.2], fun u => trajectory (u + τ),
    ⟨by simp, fun u hu => hAfter _ ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩, by simp⟩
  intro u hu
  have hMaps : Set.MapsTo (fun u : ℝ => u + τ) (Set.Icc 0 (d - τ)) (Set.Icc 0 d) :=
    fun x hx => ⟨by linarith [hx.1, hτ.1], by linarith [hx.2]⟩
  have hShift : HasDerivWithinAt (fun u : ℝ => u + τ) 1 (Set.Icc 0 (d - τ)) u :=
    (hasDerivWithinAt_id u _).add_const τ
  have h := (hSolves (u + τ) (hMaps hu)).scomp u hShift hMaps
  simpa [Function.comp_def] using h

/-- `evolve_split` for an evolution that carries a clock next to its state. -/
theorem evolve_split_clocked {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ode : E → E) (before after : E × ℝ → Prop) (s : E × ℝ) (d τ : ℝ)
    (trajectory : ℝ → E × ℝ) (hStart : trajectory 0 = s)
    (hSolves : Evolvable.denotation (ode, timeODE) trajectory (Set.Icc 0 d))
    (hτ : τ ∈ Set.Icc 0 d)
    (hBefore : ∀ t ∈ Set.Icc 0 τ, before (trajectory t))
    (hAfter : ∀ t ∈ Set.Icc τ d, after (trajectory t)) :
    trajectory τ ∈ SetM.run (evolve (ode, timeODE) before s) ∧
      trajectory d ∈ SetM.run (evolve (ode, timeODE) after (trajectory τ)) := by
  refine ⟨(mem_evolve_iff _ _ _ _).mpr ⟨τ, hτ.1, trajectory, ⟨hStart, hBefore,
    Evolvable.rest_closed (ode, timeODE) trajectory (Set.Icc_subset_Icc_right hτ.2) hSolves⟩,
      rfl⟩, ?_⟩
  have hMaps : Set.MapsTo (fun u : ℝ => u + τ) (Set.Icc 0 (d - τ)) (Set.Icc 0 d) :=
    fun x hx => ⟨by linarith [hx.1, hτ.1], by linarith [hx.2]⟩
  have hShift : ∀ u, HasDerivWithinAt (fun u : ℝ => u + τ) 1 (Set.Icc 0 (d - τ)) u :=
    fun u => (hasDerivWithinAt_id u _).add_const τ
  have hState : ∀ u ∈ Set.Icc 0 (d - τ), HasDerivWithinAt (fun u => (trajectory (u + τ)).1)
      (ode (trajectory (u + τ)).1) (Set.Icc 0 (d - τ)) u := by
    intro u hu
    have h := (hSolves.1 (u + τ) (hMaps hu)).scomp u (hShift u) hMaps
    simp only [Function.comp_def, one_smul] at h
    exact h
  have hClock : ∀ u ∈ Set.Icc 0 (d - τ), HasDerivWithinAt (fun u => (trajectory (u + τ)).2)
      1 (Set.Icc 0 (d - τ)) u := by
    intro u hu
    have hTime : ∀ t ∈ Set.Icc (0 : ℝ) d,
        HasDerivWithinAt (fun t => (trajectory t).2) 1 (Set.Icc 0 d) t := hSolves.2
    have hAt : HasDerivWithinAt (fun t => (trajectory t).2) 1 (Set.Icc 0 d) (u + τ) :=
      hTime (u + τ) (hMaps hu)
    have h := HasDerivWithinAt.comp (h := fun u : ℝ => u + τ) u hAt (hShift u) hMaps
    rw [mul_one] at h
    exact h
  exact (mem_evolve_iff _ _ _ _).mpr ⟨d - τ, by linarith [hτ.2], fun u => trajectory (u + τ),
    ⟨by simp, fun u hu => hAfter _ ⟨by linarith [hu.1], by linarith [hu.2]⟩, hState, hClock⟩,
      by simp⟩

/-- `evolve_split_clocked` for a state with named fields (`ODEState`): its ODE is the one on the
tuple of its fields. -/
theorem ODEState.evolve_split_clocked {S E : Type} [ODEState S E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ode : S → S) (before after : S × ℝ → Prop) (s : S × ℝ) (d τ : ℝ)
    (trajectory : ℝ → S × ℝ) (hStart : trajectory 0 = s)
    (hSolves : Evolvable.denotation (ode, timeODE) trajectory (Set.Icc 0 d))
    (hτ : τ ∈ Set.Icc 0 d)
    (hBefore : ∀ t ∈ Set.Icc 0 τ, before (trajectory t))
    (hAfter : ∀ t ∈ Set.Icc τ d, after (trajectory t)) :
    trajectory τ ∈ SetM.run (evolve (ode, timeODE) before s) ∧
      trajectory d ∈ SetM.run (evolve (ode, timeODE) after (trajectory τ)) := by
  refine ⟨(mem_evolve_iff _ _ _ _).mpr ⟨τ, hτ.1, trajectory, ⟨hStart, hBefore,
    Evolvable.rest_closed (ode, timeODE) trajectory (Set.Icc_subset_Icc_right hτ.2) hSolves⟩,
      rfl⟩, ?_⟩
  have hMaps : Set.MapsTo (fun u : ℝ => u + τ) (Set.Icc 0 (d - τ)) (Set.Icc 0 d) :=
    fun x hx => ⟨by linarith [hx.1, hτ.1], by linarith [hx.2]⟩
  have hShift : ∀ u, HasDerivWithinAt (fun u : ℝ => u + τ) 1 (Set.Icc 0 (d - τ)) u :=
    fun u => (hasDerivWithinAt_id u _).add_const τ
  have hState : ∀ u ∈ Set.Icc 0 (d - τ),
      HasDerivWithinAt (fun u => toFields (trajectory (u + τ)).1)
        (toFields (ode (ofFields (toFields (trajectory (u + τ)).1)))) (Set.Icc 0 (d - τ)) u := by
    intro u hu
    have h := (hSolves.1 (u + τ) (hMaps hu)).scomp u (hShift u) hMaps
    simp only [Function.comp_def, one_smul] at h
    exact h
  have hClock : ∀ u ∈ Set.Icc 0 (d - τ), HasDerivWithinAt (fun u => (trajectory (u + τ)).2)
      1 (Set.Icc 0 (d - τ)) u := by
    intro u hu
    have hTime : ∀ t ∈ Set.Icc (0 : ℝ) d,
        HasDerivWithinAt (fun t => (trajectory t).2) 1 (Set.Icc 0 d) t := hSolves.2
    have h := HasDerivWithinAt.comp (h := fun u : ℝ => u + τ) u (hTime (u + τ) (hMaps hu))
      (hShift u) hMaps
    rw [mul_one] at h
    exact h
  exact (mem_evolve_iff _ _ _ _).mpr ⟨d - τ, by linarith [hτ.2], fun u => trajectory (u + τ),
    ⟨by simp, fun u hu => hAfter _ ⟨by linarith [hu.1], by linarith [hu.2]⟩, hState, hClock⟩,
      by simp⟩

/-- An initially negative observable stays negative if its derivative is strictly
negative at every domain state where the observable is nonnegative. -/
theorem noCrossing
    [Evolvable α σ] {ode : α} {domain pre : σ → Prop}
    (gap gap' : σ → ℝ)
    (hPrime : HasPrime (Evolvable.denotation ode) domain gap gap')
    (hInit : ∀ st, pre st → gap st < 0)
    (hInward : ∀ st, domain st → 0 ≤ gap st → gap' st < 0) :
    Ensures (evolve ode domain) pre (fun st => gap st < 0) := by
  intro initial hInitial
  apply Triple.iff.mp (evolveSemantic_spec (Q := fun st => gap st < 0)
    (Evolvable.denotation ode) domain initial)
  intro duration hDuration path hEvolution
  have hDeriv := hPrime path _ hEvolution.2.2 hEvolution.2.1
  have hContinuous : ContinuousOn (gap ∘ path) (Set.Icc 0 duration) :=
    fun t ht => (hDeriv t ht).continuousWithinAt
  obtain ⟨t, ht, hMax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hDuration) hContinuous
  by_contra hFinal
  have hGap : 0 ≤ gap (path t) := (not_lt.mp hFinal).trans (hMax ⟨hDuration, le_rfl⟩)
  have hTime : 0 < t := by
    apply lt_of_le_of_ne ht.1
    rintro rfl
    exact (not_lt_of_ge hGap) (hEvolution.1 ▸ hInit initial hInitial)
  have hTangent : (0 : ℝ) - t ∈ posTangentConeAt (Set.Icc 0 duration) t :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0 : ℝ) duration).segment_subset ht ⟨le_rfl, hDuration⟩)
  have hSlope : -t * gap' (path t) ≤ 0 := by
    simpa using hMax.isLocalMaxOn.hasFDerivWithinAt_nonpos
      (hDeriv t ht).hasFDerivWithinAt hTangent
  exact (not_lt_of_ge hSlope)
    (mul_pos_of_neg_of_neg (neg_neg_of_pos hTime) (hInward _ (hEvolution.2.1 t ht) hGap))

/-- Rule `(DR)` (Differential Refinement) -/
theorem dR [Evolvable α σ]
    {ode : α} {H₁ H₂ : σ → Prop} {pre : σ → Prop}
    (hdom : ∀ st, H₁ st → H₂ st) :
    ∀ st, pre st → SetM.run (evolve ode H₁ st) ⊆ SetM.run (evolve ode H₂ st) := by
  intro st _ final hfinal
  obtain ⟨duration, hduration, trajectory, hEvolution, rfl⟩ := (mem_evolve_iff _ _ _ _).mp hfinal
  exact (mem_evolve_iff _ _ _ _).mpr ⟨duration, hduration, trajectory,
    ⟨hEvolution.1, fun t ht => hdom _ (hEvolution.2.1 t ht), hEvolution.2.2⟩, rfl⟩

/-- Rule `(DC)` (Differential Cut as Equivalence) -/
theorem Equiv.dC [Evolvable α σ] {ode : α} {H₁ H₂ : σ → Prop} {pre : σ → Prop}
    (hcut : pre [[evolve ode H₁]] H₂) :
    ∀ st, pre st →
      SetM.run (evolve ode H₁ st) =
      SetM.run (evolve ode (fun s => H₁ s ∧ H₂ s) st) := by
  intro initial hPre
  apply Set.Subset.antisymm
  · intro final hfinal
    obtain ⟨duration, hduration, trajectory, hEvolution, rfl⟩ :=
      (mem_evolve_iff _ _ _ _).mp hfinal
    have hCutAlong : ∀ t ∈ Set.Icc (0 : ℝ) duration, H₂ (trajectory t) := fun t ht =>
      hcut initial hPre (trajectory t)
        (evolve_prefix_closed ode H₁ initial duration trajectory hEvolution t ht)
    exact (mem_evolve_iff _ _ _ _).mpr ⟨duration, hduration, trajectory,
      ⟨hEvolution.1, fun t ht => ⟨hEvolution.2.1 t ht, hCutAlong t ht⟩, hEvolution.2.2⟩, rfl⟩
  · exact dR (pre := pre) (fun _ h => h.1) initial hPre

/-! ## Closed sets

A set given by a predicate is closed when the predicate is built from closed pieces. The tactic
`event_closed` of `CPSLib.Tactic.ModelObligations` applies these rules to the regions of
models. -/

theorem isClosed_and {S : Type*} [TopologicalSpace S] {P Q : S → Prop}
    (hP : IsClosed {s | P s}) (hQ : IsClosed {s | Q s}) :
    IsClosed {s | P s ∧ Q s} :=
  hP.inter hQ

theorem isClosed_or {S : Type*} [TopologicalSpace S] {P Q : S → Prop}
    (hP : IsClosed {s | P s}) (hQ : IsClosed {s | Q s}) :
    IsClosed {s | P s ∨ Q s} :=
  hP.union hQ

theorem isClosed_forall {S : Type*} {ι : Sort*} [TopologicalSpace S] {P : ι → S → Prop}
    (hP : ∀ i, IsClosed {s | P i s}) :
    IsClosed {s | ∀ i, P i s} := by
  have heq : {s | ∀ i, P i s} = ⋂ i, {s | P i s} := by
    ext s
    simp
  rw [heq]
  exact isClosed_iInter hP

theorem isClosed_ge {S α : Type*} [TopologicalSpace S] [TopologicalSpace α]
    [Preorder α] [OrderClosedTopology α] {f g : S → α}
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed {s | f s ≥ g s} :=
  isClosed_le hg hf

theorem isClosed_true {S : Type*} [TopologicalSpace S] :
    IsClosed {_s : S | True} :=
  isClosed_univ

theorem isClosed_false {S : Type*} [TopologicalSpace S] :
    IsClosed {_s : S | False} :=
  isClosed_empty

/-- A conjunction of predicates, one for each member of a nonempty family, is closed within `Q`
if each of them is closed within `Q`. Each event of an event-triggered model contributes one
conjunct to the evolution domain. -/
theorem isClosed_forall_and {S E : Type*} [TopologicalSpace S] [Nonempty E]
    {P : E → S → Prop} {Q : S → Prop} (h : ∀ e, IsClosed {s | P e s ∧ Q s}) :
    IsClosed {s | (∀ e, P e s) ∧ Q s} := by
  have heq : {s | (∀ e, P e s) ∧ Q s} = ⋂ e, {s | P e s ∧ Q s} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h e => ⟨h.1 e, h.2⟩, fun h => ⟨fun e => (h e).1, (h (Classical.arbitrary E)).2⟩⟩
  rw [heq]
  exact isClosed_iInter h

/-! ## Derivatives -/

/-- A function with zero derivative on `[0, T]` has the same value at both ends. -/
theorem constant_of_zero_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (T : ℝ) (hT : 0 ≤ T)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f 0 (Set.Icc 0 T) t) : f T = f 0 := by
  have hbound := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (C := 0) (fun _ _ => by simp) T ⟨hT, le_rfl⟩
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hbound

/-- Along an evolution with a clock `t' = 1`, the clock only grows. -/
theorem clock_le_of_mem_evolve {D S : Type} [Evolvable D S] (ode : D) (dom : S × ℝ → Prop)
    {s s' : S} {d d' : ℝ} (h : (s', d') ∈ SetM.run (evolve (ode, timeODE) dom (s, d))) :
    d ≤ d' := by
  obtain ⟨τ, hτ, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp h
  have hClock : ∀ t ∈ Set.Icc 0 τ,
      HasDerivWithinAt (fun t => (traj t).2 - t) 0 (Set.Icc 0 τ) t := by
    intro t ht
    have h := (hEvol.2.2.2 t ht).sub (hasDerivWithinAt_id t (Set.Icc 0 τ))
    simp only [timeODE, sub_self] at h
    exact h
  have hConst := constant_of_zero_derivative _ τ hτ hClock
  have hStart : (traj 0).2 = d := congrArg Prod.snd hEvol.1
  have hStop : (traj τ).2 = d' := congrArg Prod.snd hEnd
  simp only [sub_zero, hStart, hStop] at hConst
  linarith

/-- Derivative through a `min`: it suffices that both branches have the same derivative
wherever they are the minimum. -/
theorem min_comp_deriv {r q : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {s : Set ℝ} {x k : ℝ}
    (hr : ContinuousWithinAt r s x) (hq : ContinuousWithinAt q s x)
    (hleft : r x ≤ q x → HasDerivWithinAt (fun y => F y (r y)) k s x)
    (hright : q x ≤ r x → HasDerivWithinAt (fun y => F y (q y)) k s x) :
    HasDerivWithinAt (fun y => F y (min (r y) (q y))) k s x := by
  rcases lt_trichotomy (r x) (q x) with h | h | h
  · apply (hleft h.le).congr_of_eventuallyEq
    · exact (hr.eventually_lt hq h).mono fun y hy => by dsimp; rw [min_eq_left hy.le]
    · rw [min_eq_left h.le]
  · have hl : HasDerivWithinAt (fun y => F y (min (r y) (q y))) k
        (s ∩ {y | r y ≤ q y}) x := by
      apply ((hleft h.le).mono Set.inter_subset_left).congr
      · intro y hy; rw [min_eq_left hy.2]
      · rw [min_eq_left h.le]
    have hg : HasDerivWithinAt (fun y => F y (min (r y) (q y))) k
        (s ∩ {y | q y ≤ r y}) x := by
      apply ((hright h.ge).mono Set.inter_subset_left).congr
      · intro y hy; rw [min_eq_right hy.2]
      · rw [min_eq_right h.ge]
    apply (hl.union hg).mono
    intro y hy
    rcases le_total (r y) (q y) with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  · apply (hright h.le).congr_of_eventuallyEq
    · exact (hq.eventually_lt hr h).mono fun y hy => by dsimp; rw [min_eq_right hy.le]
    · rw [min_eq_right h.le]

/-! ## Real functions on an interval -/

/-- A function whose derivative is never positive on `[0, T]` stays below its start there. -/
theorem le_start_of_deriv_nonpos {T : ℝ} (g g' : ℝ → ℝ)
    (hg : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt g (g' s) (Set.Icc 0 T) s)
    (hg' : ∀ s ∈ Set.Icc 0 T, g' s ≤ 0) : ∀ t ∈ Set.Icc 0 T, g t ≤ g 0 := by
  intro t ht
  have hSub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  exact SemanticODE.preservedByDerivative_le t ht.1 g g'
    (fun s hs => (hg s (hSub hs)).mono hSub) (fun s hs => hg' s (hSub hs))

/-- A continuous function that starts nonnegative on `[0, T]` stays nonnegative up to its first
zero `τ`, or up to `T` if it has none. A speed under braking, for example, until the stop. -/
theorem nonneg_until_zero {T : ℝ} (hT : 0 ≤ T) (v : ℝ → ℝ)
    (hv : ContinuousOn v (Set.Icc 0 T)) (h0 : 0 ≤ v 0) :
    ∃ τ ∈ Set.Icc 0 T, (∀ t ∈ Set.Icc 0 τ, 0 ≤ v t) ∧ (τ = T ∨ v τ = 0) := by
  by_cases hPos : ∀ t ∈ Set.Icc 0 T, 0 < v t
  · exact ⟨T, ⟨hT, le_rfl⟩, fun t ht => (hPos t ht).le, Or.inl rfl⟩
  push Not at hPos
  set Z := Set.Icc 0 T ∩ v ⁻¹' Set.Iic 0
  have hZne : Z.Nonempty := by
    obtain ⟨t, ht, hvt⟩ := hPos
    exact ⟨t, ht, hvt⟩
  have hZclosed : IsClosed Z := hv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZbdd : BddBelow Z := ⟨0, fun t ht => ht.1.1⟩
  have hτ : sInf Z ∈ Z := hZclosed.csInf_mem hZne hZbdd
  set τ := sInf Z
  have hBefore : ∀ t ∈ Set.Ico 0 τ, 0 ≤ v t := by
    intro t ht
    by_contra hNeg
    push Not at hNeg
    have : τ ≤ t := csInf_le hZbdd ⟨⟨ht.1, ht.2.le.trans hτ.1.2⟩, hNeg.le⟩
    linarith [ht.2]
  have hAll : ∀ t ∈ Set.Icc 0 τ, 0 ≤ v t := by
    rcases eq_or_lt_of_le hτ.1.1 with h | h
    · intro t ht
      obtain rfl : t = 0 := le_antisymm (h ▸ ht.2) ht.1
      exact h0
    · have hClosed : IsClosed (Set.Icc 0 T ∩ v ⁻¹' Set.Ici 0) :=
        hv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hSub : Set.Ico 0 τ ⊆ Set.Icc 0 T ∩ v ⁻¹' Set.Ici 0 :=
        fun t ht => ⟨⟨ht.1, ht.2.le.trans hτ.1.2⟩, hBefore t ht⟩
      have hClosure := closure_minimal hSub hClosed
      rw [closure_Ico h.ne] at hClosure
      exact fun t ht => (hClosure ht).2
  exact ⟨τ, hτ.1, hAll, Or.inr (le_antisymm hτ.2 (hAll τ ⟨hτ.1.1, le_rfl⟩))⟩

/-! ## Loops over ranges -/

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

/-! ## Finite runs

Safety contracts quantify over all runs; liveness and counterexamples need one successful run.
`repeatStep step n` takes exactly `n` steps, `finiteLoop` a nondeterministic number of them, and
`Reach step x y` says that some number of steps leads from `x` to `y`. -/

def repeatStep {σ : Type} (step : σ → SetM σ) : ℕ → σ → SetM σ
  | 0, x => pure x
  | n + 1, x => do
      let y ← step x
      repeatStep step n y

theorem forIn_list_repeat {α σ : Type} (step : σ → SetM σ) (xs : List α) (x : σ) :
    forIn xs x (fun _ st => do let next ← step st; pure (ForInStep.yield next)) =
      repeatStep step xs.length x := by
  induction xs generalizing x with
  | nil => simp [repeatStep]
  | cons a xs ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind]
    simp only [ih, List.length_cons, repeatStep]

theorem forIn_range_repeat {σ : Type} (step : σ → SetM σ) (n : ℕ) (x : σ) :
    forIn [:n] x (fun _ st => do let next ← step st; pure (ForInStep.yield next)) =
      repeatStep step n x := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_list_repeat]
  simp [Std.Legacy.Range.size]

theorem repeatStep_add {σ : Type} (step : σ → SetM σ) (n m : ℕ) (x : σ) :
    repeatStep step (n + m) x = (do let y ← repeatStep step n x; repeatStep step m y) := by
  induction n generalizing x with
  | zero => simp [repeatStep]
  | succ n ih => simp [repeatStep, Nat.succ_add, ih, bind_assoc]

def finiteLoop {σ : Type} (step : σ → SetM σ) (x : σ) : SetM σ := do
  let n ← choose ℕ
  repeatStep step n x

def Reach {σ : Type} (step : σ → SetM σ) (x y : σ) : Prop :=
  ∃ n, y ∈ SetM.run (repeatStep step n x)

theorem reach_refl {σ : Type} (step : σ → SetM σ) (x : σ) : Reach step x x :=
  ⟨0, Set.mem_singleton x⟩

theorem reach_prepend {σ : Type} (step : σ → SetM σ) (x y z : σ)
    (hxy : y ∈ SetM.run (step x)) (hyz : Reach step y z) : Reach step x z := by
  obtain ⟨n, hn⟩ := hyz
  exact ⟨n + 1, mem_run_bind_of hxy hn⟩

theorem reach_trans {σ : Type} (step : σ → SetM σ) (x y z : σ)
    (hxy : Reach step x y) (hyz : Reach step y z) : Reach step x z := by
  obtain ⟨n, hn⟩ := hxy
  obtain ⟨m, hm⟩ := hyz
  apply Exists.intro (n + m)
  rw [repeatStep_add]
  exact mem_run_bind_of hn hm

theorem reach_run {σ : Type} (step : σ → SetM σ) (x y : σ)
    (h : Reach step x y) : y ∈ SetM.run (finiteLoop step x) := by
  obtain ⟨n, hn⟩ := h
  exact mem_run_bind_of (Set.mem_univ n) hn

end CPSLib
