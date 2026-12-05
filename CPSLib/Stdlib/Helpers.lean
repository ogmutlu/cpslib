import CPSLib.Core.ODE
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Helpers

General facts used across the standard library and the examples: membership in an evolution,
an ODE no-crossing rule, differential refinement (`dR`) and differential cut as an equivalence
(`Equiv.dC`), two derivative facts, lemmas about loops over ranges in `SetM`, and finite runs of
a step function (`repeatStep`, `Reach`).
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

/-! ## Derivatives -/

/-- A function with zero derivative on `[0, T]` has the same value at both ends. -/
theorem constant_of_zero_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (T : ℝ) (hT : 0 ≤ T)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f 0 (Set.Icc 0 T) t) : f T = f 0 := by
  have hbound := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (C := 0) (fun _ _ => by simp) T ⟨hT, le_rfl⟩
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hbound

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
