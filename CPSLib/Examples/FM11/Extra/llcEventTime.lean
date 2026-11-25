import CPSLib.Stdlib.Triggered
import CPSLib.Tactic.Triggered
import CPSLib.Stdlib.ODEFacts
import CPSLib.Core.QODE
import CPSLib.Tactic.OdeDeriv

/-!
# Local Lane Control (FM11) using Triggered Plant API

Demonstrates Layer 1 (`CPSLib.Stdlib.Triggered`) on Models 8 & 9 of Loos's dRL thesis
with direct predicates and readable imperative `do`-notation hybrid programs:
- `PosReal` enforces `0 < maxDelay`.
- `llcRegions` gives the closed event region `H` and uses the default closed complement.
- `llcController` is a plain imperative `State → SetM Control` function; `llcEvent` and
  `llcTimed` certify non-deadlock automatically under `bounds := 0 ≤ A ∧ 0 < B`.
- `vcgen` proves weak position order for `llcEvent`. Refinement transfers it to `llcTimed`,
  and the generated program equality gives it to `llcTimedHP`.
-/

namespace FM11.EventAndTime

open CPSLib CPSLib.Refinement Std.WP

abbrev Car := ℕ
abbrev ODEVars := (Car → ℝ) × (Car → ℝ)
abbrev Control := Car → ℝ
abbrev Qode := Set Car × (ODEVars → ODEVars)

/-- Shared physical plant for follower `f` and leader `l` moving forward. -/
def llcPlant (f l : Car) : Plant ODEVars Control Qode where
  dynamics a := ({f, l}, fun (_, v) => (v, a))
  domain := fun (_, v) => 0 ≤ v f ∧ 0 ≤ v l

/-- Event regions for LLC: `closed_event` and `outside_covers` are proved automatically. -/
def llcRegions (B : ℝ) (f l : Car) : EventRegions ODEVars where
  eventRegion := fun (x, v) =>
    x f ≤ x l ∧ x f + v f ^ 2 / (2 * B) ≤ x l + v l ^ 2 / (2 * B)
  -- following is commented out because it is automatically generated
  --outsideRegion := fun (x, v) =>
  --  x l ≤ x f ∨ x l + v l ^ 2 / (2 * B) ≤ x f + v f ^ 2 / (2 * B)

/-- Event-triggered strict safety predicate (Model 8, eq. (6.11)). -/
def Safe (B : ℝ) (f l : Car) (x v : Car → ℝ) : Prop :=
  x f < x l ∧ x f + v f ^ 2 / (2 * B) < x l + v l ^ 2 / (2 * B)

/-- Time-triggered response-time guard (Model 9, eq. (6.21)). -/
def Safe_ε (A B : ℝ) (ε : PosReal) (f l : Car) (x v : Car → ℝ) : Prop :=
  x f + v f ^ 2 / (2 * B) + (A / B + 1) * (A / 2 * (ε : ℝ) ^ 2 + ε * v f) <
    x l + v l ^ 2 / (2 * B)

/-- Readable imperative LLC controller parameterized by the normal-mode guard `guard x v`. -/
def llcController (A B : ℝ) (f l : Car) (guard : (x v : Car → ℝ) → Prop) (x v : Car → ℝ) := do
  let al ← chooseFrom {al : ℝ | -B ≤ al ∧ al ≤ A}
  let af ←
    (do return -B)
    <|>
    (do
      ensure (guard x v)
      chooseFrom {af : ℝ | -B ≤ af ∧ af ≤ A})
  let a ← chooseFrom {a : Car → ℝ | a l = al ∧ a f = af}
  return a

/-- Event-triggered LLC model (Model 8); controller totality is certified automatically. -/
def llcEvent (A B : ℝ) (f l : Car) : EventModel (llcPlant f l) where
  regions := llcRegions B f l
  controller := fun (x, v) => llcController A B f l (Safe B f l) x v
  bounds := 0 ≤ A ∧ 0 < B
  total := by controller_total

#show_hp llcEvent

/-- Time-triggered LLC model (Model 9); controller totality is certified automatically. -/
def llcTimed (A B : ℝ) (maxDelay : PosReal) (f l : Car) : TimedModel (llcPlant f l) where
  maxDelay := maxDelay
  controller := fun ε (x, v) => llcController A B f l (Safe_ε A B ε f l) x v
  bounds := 0 ≤ A ∧ 0 < B
  total := by controller_total

#show_hp llcTimed

/-! ### Refinement proofs -/

private noncomputable def stopMargin (B : ℝ) (f l : Car) : ODEVars → ℝ :=
  fun (x, v) => (x l + v l ^ 2 / (2 * B)) - (x f + v f ^ 2 / (2 * B))

private theorem llcTimedFlow_preservesSafe {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    {f l : Car} {ε : PosReal} {x v : Car → ℝ} {a : Car → ℝ} (hSafe : Safe B f l x v)
    (ha : a ∈ SetM.run (llcController A B f l (Safe_ε A B ε f l) x v)) :
    (llcPlant f l).StaysIn (fun (x, v) => Safe B f l x v) ε (x, v) a := by
  simp only [llcController, mem_run_bind, mem_run_chooseFrom, mem_run_orElse,
    mem_run_pure, mem_run_ensure, Set.mem_ofPred_eq, exists_const] at ha
  obtain ⟨al, hal, af, haf, hEqL, hEqF⟩ := ha
  let ode := ((llcPlant f l).dynamics a, timeODE)
  let domain : ODEVars × ℝ → Prop := fun (s, t) => t ≤ ε ∧ (llcPlant f l).domain s
  let pre : ODEVars × ℝ → Prop := fun (s, t) => s = (x, v) ∧ t = 0
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  have hMargin : (llcPlant f l).StaysIn (fun s => 0 < stopMargin B f l s) ε (x, v) a := by
    rcases haf with hBrake | ⟨hResponse, hafBounds⟩
    · apply (llcPlant f l).staysIn_pos_of_reserve ε (stopMargin B f l)
        (fun _ => 0) (fun ((_, v'), _) => (v' l * (B + a l) - v' f * (B + a f)) / B)
      · ode_deriv [llcPlant, timeODE, stopMargin, divAsMul]
        field_simp [ne_of_gt hB]; ring
      · exact sub_pos.mpr hSafe.2
      · intro ⟨_, v'⟩ _ _ ⟨_, hvl⟩
        dsimp only
        rw [hEqF, hBrake, add_neg_cancel, mul_zero, sub_zero]
        exact div_nonneg (mul_nonneg hvl (by linarith [hal.1, hEqL])) hB.le
      · intro _ _ _ _; exact le_rfl
    · apply (llcPlant f l).staysIn_pos_of_reserve ε (stopMargin B f l)
        (fun (s, t) => (A / B + 1) * (A / 2 * (ε - t) ^ 2 + (ε - t) * s.2 f))
        (fun ((_, v'), t) =>
          (v' l * (B + a l) + (A - a f) * (v' f + (A + B) * (ε - t))) / B)
      · ode_deriv [llcPlant, timeODE, stopMargin, divAsMul]
        field_simp [ne_of_gt hB]; ring
      · dsimp [Safe_ε, stopMargin] at hResponse ⊢
        linarith
      · intro ⟨_, v'⟩ t ht ⟨hvf, hvl⟩
        exact div_nonneg (add_nonneg
          (mul_nonneg hvl (by linarith [hal.1, hEqL]))
          (mul_nonneg (sub_nonneg.mpr (hEqF ▸ hafBounds.2))
            (add_nonneg hvf (mul_nonneg (by positivity) (sub_nonneg.mpr ht))))) hB.le
      · intro ⟨_, v'⟩ t ht ⟨hvf, _⟩
        have hRem := sub_nonneg.mpr ht
        positivity
  apply dC (post := fun ((x', v'), _) => Safe B f l x' v') hMargin
  let cutDomain (s : ODEVars × ℝ) := domain s ∧ 0 < stopMargin B f l s.1
  let gap : ODEVars × ℝ → ℝ := fun ((x', _), _) => x' f - x' l
  let gap' : ODEVars × ℝ → ℝ := fun ((_, v'), _) => v' f - v' l
  have hOrder : Ensures (evolve ode cutDomain) pre (fun s => gap s < 0) := by
    apply noCrossing gap gap'
    · ode_deriv [ode, llcPlant, timeODE, gap, gap']
    · rintro ⟨s, t⟩ ⟨rfl, rfl⟩
      exact sub_neg.mpr hSafe.1
    · rintro ⟨⟨xt, vt⟩, _⟩ ⟨⟨_, hvf, hvl⟩, hPos⟩ hGap
      dsimp [stopMargin, gap, gap'] at hPos hGap ⊢
      by_contra hBad
      have hSpeed : vt l ≤ vt f := by linarith
      have hSq := sq_le_sq' (by linarith : -vt f ≤ vt l) hSpeed
      have hStopping := div_le_div_of_nonneg_right hSq (show 0 ≤ 2 * B by positivity)
      linarith
  have hPositive : Ensures (evolve ode cutDomain) pre (fun s => 0 < stopMargin B f l s.1) :=
    dW fun _ h => h.2
  rintro initial hInitial ⟨⟨xEnd, vEnd⟩, clock⟩ hFinal
  exact ⟨sub_neg.mp (hOrder initial hInitial _ hFinal),
    sub_pos.mp (hPositive initial hInitial _ hFinal)⟩

/-- Time-triggered LLC refines event-triggered LLC from any strictly safe state;
`hControl` is discharged automatically by `controller_refines`. -/
theorem llcTimed_refines_llcEvent (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B)
    (maxDelay : PosReal) (f l : Car) (x v : Car → ℝ)
    (hSafe : Safe B f l x v) :
    SetM.run ((llcTimed A B maxDelay f l).program (x, v)) ⊆
      SetM.run ((llcEvent A B f l).program (x, v)) :=
  (llcTimed A B maxDelay f l).refines_event (llcEvent A B f l)
    (invariant := fun (x, v) => Safe B f l x v)
    (x, v) default 0 hSafe
    (fun ⟨_, _⟩ ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩)
    (hFlow := fun ⟨_, _⟩ _ _ hs ha => llcTimedFlow_preservesSafe hA hB hs ha)

/-! ### Safety of Models 8 and 9 -/

private theorem llcOutside_not_safe {B : ℝ} {f l : Car} {x v : Car → ℝ}
    (hOutside : (llcRegions B f l).outsideRegion (x, v)) : ¬ Safe B f l x v := by
  have hOpen : IsOpen {st : ODEVars | Safe B f l st.1 st.2} := by
    have hPosition (i : Car) : Continuous (fun st : ODEVars => st.1 i) := by fun_prop
    have hStopping (i : Car) :
        Continuous (fun st : ODEVars => st.1 i + st.2 i ^ 2 / (2 * B)) := by fun_prop
    exact (isOpen_lt (hPosition f) (hPosition l)).inter
      (isOpen_lt (hStopping f) (hStopping l))
  have hSubset : {st : ODEVars | ¬ (llcRegions B f l).eventRegion st} ⊆
      {st : ODEVars | Safe B f l st.1 st.2}ᶜ := by
    intro st hNot hSafe
    exact hNot ⟨hSafe.1.le, hSafe.2.le⟩
  exact closure_minimal hSubset hOpen.isClosed_compl hOutside

private theorem llcBraking_preservesRegion {B : ℝ} (hB : 0 < B)
    {f l : Car} {a : Control} (hLead : -B ≤ a l) (hBrake : a f = -B) :
    Ensures (evolve ((llcPlant f l).dynamics a, timeODE) (fun (st, _) =>
        (llcRegions B f l).outsideRegion st ∧ (llcPlant f l).domain st))
      (fun (st, _) => (llcRegions B f l).eventRegion st)
      (fun (st, _) => (llcRegions B f l).eventRegion st) := by
  let ode := ((llcPlant f l).dynamics a, timeODE)
  let domain : ODEVars × ℝ → Prop := fun (st, _) =>
    (llcRegions B f l).outsideRegion st ∧ (llcPlant f l).domain st
  let pre : ODEVars × ℝ → Prop := fun (st, _) => (llcRegions B f l).eventRegion st
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  have hMargin : Ensures (evolve ode domain) pre
      (fun (st, _) => 0 ≤ stopMargin B f l st) := by
    apply dIge (σ := ODEVars × ℝ) (fun (st, _) => stopMargin B f l st)
      (fun ((_, v), _) => (v l * (B + a l) - v f * (B + a f)) / B)
    · ode_deriv [ode, llcPlant, timeODE, stopMargin, divAsMul]
      field_simp [ne_of_gt hB]; ring
    · intro ⟨st, _⟩ h
      exact sub_nonneg.mpr h.2
    · intro ⟨⟨_, v⟩, _⟩ h
      simp only [hBrake, add_neg_cancel, mul_zero, sub_zero]
      exact div_nonneg (mul_nonneg h.2.2 (by linarith)) hB.le
  apply dC (post := pre) hMargin
  let cutDomain : ODEVars × ℝ → Prop := fun (st, clock) =>
    domain (st, clock) ∧ 0 ≤ stopMargin B f l st
  -- Apply the strict no-crossing rule with an arbitrary positive position offset.
  have hOrder (offset : ℝ) (hOffset : 0 < offset) :
      Ensures (evolve ode cutDomain) pre (fun ((x, _), _) => x f - x l - offset < 0) := by
    apply noCrossing (σ := ODEVars × ℝ) (fun ((x, _), _) => x f - x l - offset)
      (fun ((_, v), _) => v f - v l)
    · ode_deriv [ode, llcPlant, timeODE]
    · intro ⟨⟨x, v⟩, _⟩ h
      exact sub_neg.mpr ((sub_nonpos.mpr h.1).trans_lt hOffset)
    · rintro ⟨⟨x, v⟩, _⟩ ⟨⟨_, hvf, _⟩, hMargin⟩ hGap
      apply sub_neg.mpr
      by_contra! hSpeed
      have hSq := sq_le_sq' (by linarith : -v f ≤ v l) hSpeed
      have hStopping := div_le_div_of_nonneg_right hSq (show 0 ≤ 2 * B by positivity)
      dsimp [stopMargin] at hMargin
      linarith
  rintro initial hInitial ⟨⟨x, v⟩, clock⟩ hFinal
  have hStop : Ensures (evolve ode cutDomain) pre (fun (st, _) => 0 ≤ stopMargin B f l st) :=
    dW fun _ h => h.2
  refine ⟨?_, sub_nonneg.mp (hStop initial hInitial _ hFinal)⟩
  by_contra! hGap
  have h := hOrder (x f - x l) (sub_pos.mpr hGap) initial hInitial _ hFinal
  exact lt_irrefl _ (by simpa only [sub_self] using h)

set_option experimental.vcgen true in
/-- Thesis §6.4, Goal 4: the event controller preserves weak position order from `H`. -/
theorem llcEvent_safe :
    ∀ (A B : ℝ) (f l : Car) (st : ODEVars) (a : Control) (t : ℝ),
      (0 < B ∧ (llcRegions B f l).eventRegion st) →
        ∀ x' v' a' t', ((x', v'), a', t') ∈ SetM.run ((llcEvent A B f l).program st a t) →
          x' f ≤ x' l := by
  intro A B f l st a t hPre x' v' a' t' hRun
  have hTriple :
      ⦃0 < B ∧ (llcRegions B f l).eventRegion st⦄
        (llcEvent A B f l).program st a t
      ⦃fun ((x, _), _, _) => x f ≤ x l⦄ := by
    unfold EventModel.program
    (vcgen (errorOnMissingSpec := false) invariants
      | inv1 => fun _ _ (st, _, _) => 0 < B ∧ (llcRegions B f l).eventRegion st)
    · assumption
    · rename_i hInvariant _
      exact hInvariant.2.1
    · rename_i hInvariant _
      intro u hu
      simp only [binderNameHint]
      vcgen (errorOnMissingSpec := false)
      simp only [binderNameHint, SetM.wp_pure]
      intro result hFlow
      refine ⟨hInvariant.1, ?_⟩
      rcases hFlow with hInside | hOutside
      · exact (SemanticODE.evolveSemantic_domain_at_end _ _ hInside).1
      · simp only [llcEvent, llcController, mem_run_bind, mem_run_chooseFrom,
          mem_run_orElse, mem_run_pure, mem_run_ensure, Set.mem_ofPred_eq, exists_const] at hu
        obtain ⟨al, hLead, af, hFollower, hEqL, hEqF⟩ := hu
        have hStart := SemanticODE.evolveSemantic_domain_at_start _ _ hOutside
        have hBrake := hFollower.resolve_right (fun h => llcOutside_not_safe hStart.1 h.1)
        exact llcBraking_preservesRegion hInvariant.1 (hEqL ▸ hLead.1) (hEqF.trans hBrake)
          _ hInvariant.2 result hOutside
  exact hTriple.le_wp hPre ((x', v'), a', t') hRun

/-- The concrete timed model inherits weak position order directly from `llcEvent_safe`. -/
theorem llcTimed_safe :
    ∀ (A B : ℝ) (maxDelay : PosReal) (f l : Car) (x v : Car → ℝ),
      (0 ≤ A ∧ 0 < B ∧ Safe B f l x v) →
        ∀ x' v' a' t', ((x', v'), a', t') ∈ SetM.run ((llcTimed A B maxDelay f l).program (x, v)) →
          x' f ≤ x' l := by
  intro A B maxDelay f l x v ⟨hA, hB, hSafe⟩ x' v' a' t' hRun
  exact llcEvent_safe A B f l (x, v) default 0 ⟨hB, hSafe.1.le, hSafe.2.le⟩ x' v' a' t'
    (llcTimed_refines_llcEvent A B hA hB maxDelay f l x v hSafe hRun)

/-! ### Decorator Demo (`@[event_triggered]` / `@[time_triggered]`) -/

/-- Event-triggered LLC with separate `(x, v)` inputs and a state-only return.
`@[event_triggered]` generates `llcEventHP.model` and `llcEventHP.eq_program`. -/
@[event_triggered (bounds := 0 ≤ A ∧ 0 < B)]
def llcEventHP (A B : ℝ) (f l : Car) (x v : Car → ℝ) := do
  let eventRegion (x v : Car → ℝ) := x f ≤ x l ∧ x f + v f ^ 2 / (2 * B) ≤ x l + v l ^ 2 / (2 * B)
  let mut (x, v) := (x, v)
  let n ← choose ℕ
  for _ in [:n] do
    let a ← llcController A B f l (Safe B f l) x v
    ((x, v), _) ← evolve (ode := ((llcPlant f l).dynamics a, timeODE))
                         (domain := fun ((x, v), (_t : ℝ)) =>
                           eventRegion x v ∧ (llcPlant f l).domain (x, v))
                         ((x, v), 0)
                  <|>
                  evolve (ode := ((llcPlant f l).dynamics a, timeODE))
                         (domain := fun ((x, v), (_t : ℝ)) =>
                           closedComplement (fun (x, v) => eventRegion x v) (x, v) ∧
                           (llcPlant f l).domain (x, v))
                         ((x, v), 0)
  return x

/-- Time-triggered LLC written directly in imperative `do` notation.
`@[time_triggered]` generates `llcTimedHP.model` and `llcTimedHP.eq_program`. -/
@[time_triggered (bounds := 0 ≤ A ∧ 0 < B)]
def llcTimedHP (A B : ℝ) (maxDelay : PosReal) (f l : Car) (x v : Car → ℝ) := do
  let mut (x, v) := (x, v)
  let n ← choose ℕ
  for _ in [:n] do
    let a ← llcController A B f l (Safe_ε A B maxDelay f l) x v
    ((x, v), _) ← evolve (ode := ((llcPlant f l).dynamics a, timeODE))
                         (domain := fun ((x, v), (t : ℝ)) =>
                           t ≤ maxDelay ∧ (llcPlant f l).domain (x, v))
                         ((x, v), 0)
  return x

#show_model llcTimedHP

#check llcTimedHP.eq_program

/-- The imperative timed program inherits weak position order by its generated program equality. -/
theorem llcTimedHP_safe :
    ∀ (A B : ℝ) (maxDelay : PosReal) (f l : Car) (x v : Car → ℝ),
      (0 ≤ A ∧ 0 < B ∧ Safe B f l x v) →
        ∀ res ∈ SetM.run (llcTimedHP A B maxDelay f l x v),
          res f ≤ res l := by
  intro A B maxDelay f l x v hPre res hRun
  rw [llcTimedHP.eq_program] at hRun
  change res ∈ (fun st : ODEVars => st.1) ''
    (Prod.fst '' SetM.run ((llcTimed A B maxDelay f l).program (x, v))) at hRun
  obtain ⟨_, ⟨⟨⟨x', v'⟩, a', t'⟩, hFullRun, rfl⟩, rfl⟩ := hRun
  exact llcTimed_safe A B maxDelay f l x v hPre x' v' a' t' hFullRun

end FM11.EventAndTime
