import CPSLib.Core.Semantics
import Mathlib.Analysis.ODE.Basic

/-!
# ODE

This module connects concrete representations of ordinary differential
equations to the trajectory-based semantics defined in `CPSLib.Core.Semantics`.

The `Evolvable` typeclass assigns an ODE representation a `SemanticODE` and
records that its semantics is preserved when the time interval is restricted.
The `ODE` instance is provided for autonomous vector fields `E → E`.
The `evolve` operator then interprets any `Evolvable` ODE as a hybrid
program subject to an evolution-domain constraint.

The remainder of the module provides representation-independent proof rules
differential cut, differential weakening, and differential invariant.
Specialized invariant rules cover equality as well as non-strict and
strict inequalities.
-/

namespace CPSLib

/-- Every function has every derivative on the degenerate interval `[0, 0]`. -/
theorem hasDerivWithinAt_Icc_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (f' : E) : HasDerivWithinAt f f' (Set.Icc (0 : ℝ) 0) 0 := by
  rw [Set.Icc_self, HasDerivWithinAt, nhdsWithin_singleton, hasDerivAtFilter_iff_isLittleO,
    Filter.pure_prod, Filter.map_pure, Asymptotics.isLittleO_pure]
  simp

/--
`α` represents a type whose terms can be interpreted as ODEs over
states of type `σ`.

`denotation` interprets a value of type `α` as semantic constraints on
trajectories. `rest_closed` states that these constraints are preserved
when the time interval is restricted. `zero_duration` states that staying at a
state for no time solves every ODE, so an evolution can always start where its
domain holds, as the evolution `x' = f & Q` of dL can.
-/
class Evolvable (α : Type u) (σ : outParam (Type v)) where
  denotation : α → SemanticODE σ
  rest_closed (ode : α) : SemanticODE.RestrictionClosed (denotation ode)
  zero_duration (ode : α) (st : σ) : denotation ode (fun _ => st) (Set.Icc (0 : ℝ) 0)

/--
Interpret an autonomous vector field `ode : E → E` as the ODE
`trajectory' t = ode (trajectory t)`.
-/
instance ODE
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Evolvable (E → E) E where
  denotation := fun ode : E → E =>
    fun trajectory interval => ∀ t ∈ interval,
      HasDerivWithinAt trajectory (ode (trajectory t)) interval t
  rest_closed ode := by
    grind [SemanticODE.RestrictionClosed, HasDerivWithinAt.mono]
  zero_duration ode st := fun t ht => by
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact hasDerivWithinAt_Icc_zero (fun _ => st) (ode st)

/--
Interpret a time-dependent vector field `ode : ℝ → E → E` using mathlib's
`IsIntegralCurveOn` predicate.
-/
instance timeDependentODE
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Evolvable (ℝ → E → E) E where
  denotation := fun ode : ℝ → E → E =>
    fun trajectory interval => IsIntegralCurveOn trajectory ode interval
  rest_closed ode := by
    grind only [SemanticODE.RestrictionClosed, IsIntegralCurveOn.mono]
  zero_duration ode st := fun t ht => by
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact hasDerivWithinAt_Icc_zero (fun _ => st) (ode 0 st)

/--
Evolve two systems simultaneously on a product state. Both projected trajectories
satisfy their respective dynamics on the same time interval, so one `evolve` call
chooses a common duration. This also composes quantified and ordinary ODEs.
-/
instance product {α : Type u} {β : Type v} {σ : Type w} {τ : Type z}
    [Evolvable α σ] [Evolvable β τ] : Evolvable (α × β) (σ × τ) where
  denotation ode trajectory interval :=
    Evolvable.denotation ode.1 (fun t => (trajectory t).1) interval ∧
    Evolvable.denotation ode.2 (fun t => (trajectory t).2) interval
  rest_closed ode := fun trajectory _ _ hSubset hEvolution =>
    ⟨Evolvable.rest_closed ode.1 (fun t => (trajectory t).1) hSubset hEvolution.1,
      Evolvable.rest_closed ode.2 (fun t => (trajectory t).2) hSubset hEvolution.2⟩
  zero_duration ode st :=
    ⟨Evolvable.zero_duration ode.1 st.1, Evolvable.zero_duration ode.2 st.2⟩

/--
Evolve a state along the trajectories permitted by `ode`, subject to the
evolution-domain constraint `domain`.
-/
def evolve [Evolvable α σ] (ode : α) (domain : σ → Prop) : σ → SetM σ :=
  evolveSemantic (Evolvable.denotation ode) domain

/-- ODE modelling time `t' = 1`. -/
@[simp] def timeODE : ℝ → ℝ := fun _t => 1


/--
Differential cut: first establish `cut`, then use it as an additional
evolution-domain assumption when proving `post`.
-/
theorem dC
    [Evolvable α σ] {ode : α} {domain pre cut : σ → Prop}
    ⦃post : σ → Prop⦄
    (hcut : Ensures (evolve ode domain) pre cut)
    (hpost : Ensures
      (evolve ode (fun st => domain st ∧ cut st)) pre post) :
    Ensures (evolve ode domain) pre post :=
  SemanticODE.dCut (Evolvable.rest_closed ode) hcut hpost

/--
Differential weakening: every state satisfying the evolution domain also
satisfies the postcondition.
-/
theorem dW
    [Evolvable α σ] {ode : α} {domain pre : σ → Prop}
    ⦃post : σ → Prop⦄
    (hdom : ∀ st, domain st → post st) :
    Ensures (evolve ode domain) pre post :=
  SemanticODE.dWeakening hdom

/--
Generic differential invariant rule for a scalar observable `f`.

If the observable initially satisfies `invariantRel (f st) 0` and its derivative
`f'` satisfies `changeRel (f' st) 0` throughout the evolution domain, then we
can conclude that after the evolution we have `invariantRel (f' st) 0`
-/
theorem dI
    [Evolvable α σ]
    (invariantRel : ℝ → ℝ → Prop)
    {changeRel : ℝ → ℝ → Prop}
    [rule : DInvariantRelation invariantRel changeRel]
    {ode : α} {domain pre : σ → Prop}
    (f f' : σ → ℝ)
    (hprime : HasPrime (Evolvable.denotation ode) domain f f')
    (hinit : ∀ st, pre st → invariantRel (f st) 0)
    (hchange : ∀ st, domain st → changeRel (f' st) 0) :
    Ensures (evolve ode domain) pre (fun st => invariantRel (f st) 0) :=
  semanticDI (invariantRel := invariantRel) (changeRel := changeRel)
    (Evolvable.denotation ode) domain pre f f' hprime hinit hchange

/--
Differential invariant rule for equality. An observable that is initially
zero and has derivative zero remains zero after the evolution.
-/
theorem dIeq
    [Evolvable α σ] {ode : α} {domain pre : σ → Prop}
    (f f' : σ → ℝ)
    (hprime : HasPrime (Evolvable.denotation ode) domain f f')
    (hinit : ∀ st, pre st → f st = 0)
    (hprime_zero : ∀ st, domain st → f' st = 0) :
    Ensures (evolve ode domain) pre (fun st => f st = 0) :=
  dI Eq f f' hprime hinit hprime_zero

/--
Differential invariant rule for nonpositive observables. An observable that
is initially nonpositive and has a nonpositive derivative remains nonpositive
after the evolution.
-/
theorem dIle
    [Evolvable α σ] {ode : α} {domain pre : σ → Prop}
    (f f' : σ → ℝ)
    (hprime : HasPrime (Evolvable.denotation ode) domain f f')
    (hinit : ∀ st, pre st → f st ≤ 0)
    (hprime_le : ∀ st, domain st → f' st ≤ 0) :
    Ensures (evolve ode domain) pre (fun st => f st ≤ 0) :=
  dI (· ≤ ·) f f' hprime hinit hprime_le

/--
Differential invariant rule for strictly negative observables. An observable
that is initially negative and has a nonpositive derivative remains negative
after the evolution.
-/
theorem dIlt
    [Evolvable α σ] {ode : α} {domain pre : σ → Prop}
    (f f' : σ → ℝ)
    (hprime : HasPrime (Evolvable.denotation ode) domain f f')
    (hinit : ∀ st, pre st → f st < 0)
    (hprime_le : ∀ st, domain st → f' st ≤ 0) :
    Ensures (evolve ode domain) pre (fun st => f st < 0) :=
  dI (· < ·) f f' hprime hinit hprime_le

/--
Differential invariant rule for nonnegative observables. An observable that
is initially nonnegative and has a nonnegative derivative remains nonnegative
after the evolution.
-/
theorem dIge
    [Evolvable α σ] {ode : α} {domain pre : σ → Prop}
    (f f' : σ → ℝ)
    (hprime : HasPrime (Evolvable.denotation ode) domain f f')
    (hinit : ∀ st, pre st → f st ≥ 0)
    (hprime_ge : ∀ st, domain st → f' st ≥ 0) :
    Ensures (evolve ode domain) pre (fun st => f st ≥ 0) :=
  dI (· ≥ ·) f f' hprime hinit hprime_ge

/--
Differential invariant rule for strictly positive observables. An observable
that is initially positive and has a nonnegative derivative remains positive
after the evolution.
-/
theorem dIgt
    [Evolvable α σ] {ode : α} {domain pre : σ → Prop}
    (f f' : σ → ℝ)
    (hprime : HasPrime (Evolvable.denotation ode) domain f f')
    (hinit : ∀ st, pre st → f st > 0)
    (hprime_ge : ∀ st, domain st → f' st ≥ 0) :
    Ensures (evolve ode domain) pre (fun st => f st > 0) :=
  dI (· > ·) f f' hprime hinit hprime_ge

end CPSLib
