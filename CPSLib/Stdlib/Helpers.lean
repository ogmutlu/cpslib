import CPSLib.Core.ODE
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Helpers

General facts used across the standard library: an ODE no-crossing rule, differential
refinement (`dR`) and differential cut as an equivalence (`Equiv.dC`), and lemmas about
loops over ranges in `SetM`.
-/

namespace CPSLib

open Std.WP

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

end CPSLib
