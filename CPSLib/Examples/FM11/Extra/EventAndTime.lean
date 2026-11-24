import CPSLib.Stdlib.Triggered
import CPSLib.Tactic.Triggered
import CPSLib.Stdlib.ODEFacts
import CPSLib.Core.QODE
import CPSLib.Tactic.OdeDeriv

/-!
# Local Lane Control (FM11) using the Layer 1 Triggered Plant API

Demonstrates Layer 1 (`CPSLib.Stdlib.Triggered`) on Models 8 & 9 of Loos's dRL thesis
with direct predicates and readable imperative `do`-notation hybrid programs:
- `PosReal` enforces `0 < maxDelay`.
- `llcRegions` gives the closed event region `H` and uses the default closed complement.
- `llcController` is a plain imperative `State → SetM Control` function; `llcEvent` and
  `llcTimed` certify non-deadlock automatically under `bounds := 0 ≤ A ∧ 0 < B`.
- `vcgen` proves weak position order for `llcEvent`. Refinement transfers it to `llcMPC`
  and `llcTimed`, and the generated program equality gives it to `llcTimedHP`.
-/

namespace FM11.EventAndTime

open CPSLib CPSLib.Refinement Std.WP

abbrev Car := ℕ
abbrev State := (Car → ℝ) × (Car → ℝ)
abbrev Control := Car → ℝ
abbrev Qode := Set Car × (State → State)

/-- Shared physical plant for follower `f` and leader `l` moving forward. -/
def llcPlant (f l : Car) : Plant State Control Qode where
  dynamics a := ({f, l}, fun (_, v) => (v, a))
  domain := fun (_, v) => 0 ≤ v f ∧ 0 ≤ v l

/-- Event regions for LLC: `closed_event` and `outside_covers` are proved automatically. -/
def llcRegions (B : ℝ) (f l : Car) : EventRegions State where
  eventRegion := fun (x, v) =>
    x f ≤ x l ∧ x f + v f ^ 2 / (2 * B) ≤ x l + v l ^ 2 / (2 * B)
  -- following is commented out because it is automatically generated
  --outsideRegion := fun (x, v) =>
  --  x l ≤ x f ∨ x l + v l ^ 2 / (2 * B) ≤ x f + v f ^ 2 / (2 * B)

/-- Event-triggered strict safety predicate (Model 8, eq. (6.11)). -/
def Safe (B : ℝ) (f l : Car) (st : State) : Prop :=
  let (x, v) := st
  x f < x l ∧ x f + v f ^ 2 / (2 * B) < x l + v l ^ 2 / (2 * B)

/-- Time-triggered response-time guard (Model 9, eq. (6.21)). -/
def Safe_ε (A B : ℝ) (ε : PosReal) (f l : Car) (st : State) : Prop :=
  let (x, v) := st
  x f + v f ^ 2 / (2 * B) + (A / B + 1) * (A / 2 * (ε : ℝ) ^ 2 + ε * v f) <
    x l + v l ^ 2 / (2 * B)

/-- Readable imperative LLC controller parameterized by the normal-mode guard `guard st`. -/
def llcController (A B : ℝ) (f l : Car) (guard : State → Prop) (st : State) : SetM Control := do
  let al ← chooseFrom {al : ℝ | -B ≤ al ∧ al ≤ A}
  let af ←
    (do return -B)
    <|>
    (do
      ensure (guard st)
      chooseFrom {af : ℝ | -B ≤ af ∧ af ≤ A})
  let a ← chooseFrom {a : Control | a l = al ∧ a f = af}
  return a

/-- Event-triggered LLC model (Model 8); controller totality is certified automatically. -/
def llcEvent (A B : ℝ) (f l : Car) : EventModel (llcPlant f l) where
  regions := llcRegions B f l
  controller := llcController A B f l (Safe B f l)
  bounds := 0 ≤ A ∧ 0 < B
  total := by controller_total

#show_hp llcEvent

/-- Time-triggered LLC model (Model 9); controller totality is certified automatically. -/
def llcTimed (A B : ℝ) (maxDelay : PosReal) (f l : Car) : TimedModel (llcPlant f l) where
  maxDelay := maxDelay
  controller := fun delay => llcController A B f l (Safe_ε A B delay f l)
  bounds := 0 ≤ A ∧ 0 < B
  total := by controller_total

#show_hp llcTimed

/-! ### Refinement proofs -/

private noncomputable def stopMargin (B : ℝ) (f l : Car) : State → ℝ :=
  fun (x, v) => (x l + v l ^ 2 / (2 * B)) - (x f + v f ^ 2 / (2 * B))

private noncomputable def responseMargin (A B : ℝ) (ε : PosReal) (f l : Car) : State × ℝ → ℝ :=
  fun (st, t) => stopMargin B f l st -
    (A / B + 1) * (A / 2 * (ε - t) ^ 2 + (ε - t) * st.2 f)

private theorem mem_llcController_iff {A B : ℝ} {f l : Car}
    {guard : State → Prop} {st : State} {a : Control} :
    a ∈ SetM.run (llcController A B f l guard st) ↔
      (-B ≤ a l ∧ a l ≤ A) ∧ (a f = -B ∨ ((-B ≤ a f ∧ a f ≤ A) ∧ guard st)) := by
  change a ∈
    ⋃ al ∈ {al : ℝ | -B ≤ al ∧ al ≤ A},
      ⋃ af ∈ (({-B} : Set ℝ) ∪
        ⋃ _x ∈ {x : Unit | guard st}, {af : ℝ | -B ≤ af ∧ af ≤ A}),
        {a : Control | a l = al ∧ a f = af} ↔ _
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨al, hal, af, hBrake | ⟨_, hguard, haf⟩, hEqL, hEqF⟩
    · exact ⟨hEqL ▸ hal, Or.inl (hEqF.trans hBrake)⟩
    · exact ⟨hEqL ▸ hal, Or.inr ⟨hEqF ▸ haf, hguard⟩⟩
  · rintro ⟨hal, hBrake | ⟨haf, hguard⟩⟩
    · exact ⟨a l, hal, a f, Or.inl hBrake, rfl, rfl⟩
    · exact ⟨a l, hal, a f, Or.inr ⟨(), hguard, haf⟩, rfl, rfl⟩

private theorem llcEventCtrl_accepts {A B : ℝ} {f l : Car} {ε : PosReal} {st : State}
    (hSafe : Safe B f l st) :
    SetM.run (llcController A B f l (Safe_ε A B ε f l) st) ⊆
      SetM.run (llcController A B f l (Safe B f l) st) := by
  intro a ha
  rw [mem_llcController_iff] at ha ⊢
  exact ⟨ha.1, ha.2.imp_right fun h => ⟨h.1, hSafe⟩⟩

private theorem llcTimedFlow_preservesSafe {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    {f l : Car} {ε : PosReal} {st : State} {a : Control} (hSafe : Safe B f l st)
    (ha : a ∈ SetM.run (llcController A B f l (Safe_ε A B ε f l) st)) :
    (llcPlant f l).StaysIn (Safe B f l) ε st a := by
  rcases st with ⟨x, v⟩
  obtain ⟨hal, haf⟩ := mem_llcController_iff.mp ha
  let ode := ((llcPlant f l).dynamics a, timeODE)
  let domain : State × ℝ → Prop := fun (s, t) => t ≤ ε ∧ (llcPlant f l).domain s
  let pre : State × ℝ → Prop := fun (s, t) => s = (x, v) ∧ t = 0
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  have hMargin : Ensures (evolve ode domain) pre (fun s => 0 < stopMargin B f l s.1) := by
    rcases haf with hBrake | ⟨hafBounds, hResponse⟩
    · apply dIgt (fun s : State × ℝ => stopMargin B f l s.1)
        (fun ((_, v'), _) => (v' l * (B + a l) - v' f * (B + a f)) / B)
      · ode_deriv [ode, llcPlant, timeODE, stopMargin, divAsMul]
        field_simp [ne_of_gt hB]; ring
      · rintro ⟨s, t⟩ ⟨rfl, rfl⟩
        exact sub_pos.mpr hSafe.2
      · intro ⟨⟨_, v'⟩, _⟩ hs
        dsimp [domain, llcPlant] at hs ⊢
        rw [hBrake, add_neg_cancel, mul_zero, sub_zero]
        exact div_nonneg (mul_nonneg hs.2.2 (by linarith [hal.1])) hB.le
    · have hReserve : Ensures (evolve ode domain) pre
          (fun s => 0 < responseMargin A B ε f l s) := by
        apply dIgt (responseMargin A B ε f l)
          (fun ((_, v'), t) =>
            (v' l * (B + a l) + (A - a f) * (v' f + (A + B) * (ε - t))) / B)
        · ode_deriv [ode, llcPlant, timeODE, responseMargin, stopMargin, divAsMul]
          field_simp [ne_of_gt hB]; ring
        · rintro ⟨s, t⟩ ⟨rfl, rfl⟩
          simpa [responseMargin, stopMargin, sub_sub] using sub_pos.mpr hResponse
        · intro ⟨⟨_, v'⟩, t⟩ hs
          dsimp [domain, llcPlant] at hs ⊢
          exact div_nonneg (add_nonneg
            (mul_nonneg hs.2.2 (by linarith [hal.1]))
            (mul_nonneg (sub_nonneg.mpr hafBounds.2)
              (add_nonneg hs.2.1 (mul_nonneg (by positivity) (sub_nonneg.mpr hs.1))))) hB.le
      apply dC (post := fun s => 0 < stopMargin B f l s.1) hReserve
      apply dW
      intro final ⟨⟨hClock, hVelocity, _⟩, hPositive⟩
      have hRemaining := sub_nonneg.mpr hClock
      exact hPositive.trans_le (sub_le_self _ (by positivity))
  apply dC (post := fun (s, _) => Safe B f l s) hMargin
  let cutDomain (s : State × ℝ) := domain s ∧ 0 < stopMargin B f l s.1
  let gap : State × ℝ → ℝ := fun ((x', _), _) => x' f - x' l
  let gap' : State × ℝ → ℝ := fun ((_, v'), _) => v' f - v' l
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

/-- Auto-generated MPC time-triggered LLC (Layer 2, dRL §8.1–8.2): derived directly from
`llcEvent` and `maxDelay` with no extra invariant or `Safe_ε`. -/
def llcMPC (A B : ℝ) (maxDelay : PosReal) (f l : Car) : MPCModel (llcPlant f l) :=
  (llcEvent A B f l).toMPC maxDelay

/-- Time-triggered LLC refines event-triggered LLC from any strictly safe state. -/
theorem llcTimed_refines_llcEvent (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B)
    (maxDelay : PosReal) (f l : Car) (st : State)
    (hSafe : Safe B f l st) :
    SetM.run ((llcTimed A B maxDelay f l).program st) ⊆
      SetM.run ((llcEvent A B f l).program st) :=
  (llcTimed A B maxDelay f l).refines_event (llcEvent A B f l)
    (invariant := Safe B f l)
    st default 0 hSafe
    (fun ⟨_, _⟩ ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩)
    (fun _ _ hs => llcEventCtrl_accepts hs)
    (fun _ _ _ hs ha => llcTimedFlow_preservesSafe hA hB hs ha)

/-- Layer 2 (right step): `llcMPC` refines `llcEvent` automatically from any state in
`eventRegion` with zero invariant or ODE proofs. -/
theorem llcMPC_refines_llcEvent (A B : ℝ) (maxDelay : PosReal) (f l : Car) (st : State)
    (hRegion : (llcRegions B f l).eventRegion st) :
    SetM.run ((llcMPC A B maxDelay f l).program st) ⊆
      SetM.run ((llcEvent A B f l).program st) :=
  (llcEvent A B f l).toMPC_refines maxDelay st default 0 hRegion

/-- Layer 2 (left step): concrete `llcTimed` refines `llcMPC` using strict `Safe` as the
proof-time inductive invariant. -/
theorem llcTimed_refines_llcMPC (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B)
    (maxDelay : PosReal) (f l : Car) (st : State)
    (hSafe : Safe B f l st) :
    SetM.run ((llcTimed A B maxDelay f l).program st) ⊆
      SetM.run ((llcMPC A B maxDelay f l).program st) :=
  (llcTimed A B maxDelay f l).refines_mpc_of_invariant (llcMPC A B maxDelay f l)
    (invariant := Safe B f l)
    st default 0 hSafe
    (fun ⟨_, _⟩ ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩)
    (fun _ _ hs => llcEventCtrl_accepts hs)
    (fun _ _ _ hs ha => llcTimedFlow_preservesSafe hA hB hs ha)

/-- Composing the Layer 2 chain `llcTimed ≤ llcMPC ≤ llcEvent`. -/
theorem llcTimed_refines_llcEvent_via_mpc (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B)
    (maxDelay : PosReal) (f l : Car) (st : State)
    (hSafe : Safe B f l st) :
    SetM.run ((llcTimed A B maxDelay f l).program st) ⊆
      SetM.run ((llcEvent A B f l).program st) :=
  (llcTimed_refines_llcMPC A B hA hB maxDelay f l st hSafe).trans
    (llcMPC_refines_llcEvent A B maxDelay f l st ⟨hSafe.1.le, hSafe.2.le⟩)

/-! ### Safety of Models 8 and 9 -/

private theorem llcOutside_not_safe {B : ℝ} {f l : Car} {st : State}
    (hOutside : (llcRegions B f l).outsideRegion st) : ¬ Safe B f l st := by
  have hOpen : IsOpen {st : State | Safe B f l st} := by
    have hPosition (i : Car) : Continuous (fun st : State => st.1 i) := by fun_prop
    have hStopping (i : Car) :
        Continuous (fun st : State => st.1 i + st.2 i ^ 2 / (2 * B)) := by fun_prop
    exact (isOpen_lt (hPosition f) (hPosition l)).inter
      (isOpen_lt (hStopping f) (hStopping l))
  have hSubset : {st : State | ¬ (llcRegions B f l).eventRegion st} ⊆
      {st : State | Safe B f l st}ᶜ := by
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
  let domain : State × ℝ → Prop := fun (st, _) =>
    (llcRegions B f l).outsideRegion st ∧ (llcPlant f l).domain st
  let pre : State × ℝ → Prop := fun (st, _) => (llcRegions B f l).eventRegion st
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  have hMargin : Ensures (evolve ode domain) pre
      (fun (st, _) => 0 ≤ stopMargin B f l st) := by
    apply dIge (σ := State × ℝ) (fun (st, _) => stopMargin B f l st)
      (fun ((_, v), _) => (v l * (B + a l) - v f * (B + a f)) / B)
    · ode_deriv [ode, llcPlant, timeODE, stopMargin, divAsMul]
      field_simp [ne_of_gt hB]; ring
    · intro ⟨st, _⟩ h
      exact sub_nonneg.mpr h.2
    · intro ⟨⟨_, v⟩, _⟩ h
      simp only [hBrake, add_neg_cancel, mul_zero, sub_zero]
      exact div_nonneg (mul_nonneg h.2.2 (by linarith)) hB.le
  apply dC (post := pre) hMargin
  let cutDomain : State × ℝ → Prop := fun (st, clock) =>
    domain (st, clock) ∧ 0 ≤ stopMargin B f l st
  -- Apply the strict no-crossing rule with an arbitrary positive position offset.
  have hOrder (offset : ℝ) (hOffset : 0 < offset) :
      Ensures (evolve ode cutDomain) pre (fun ((x, _), _) => x f - x l - offset < 0) := by
    apply noCrossing (σ := State × ℝ) (fun ((x, _), _) => x f - x l - offset)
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
@[spec] theorem llcEvent_safe (A B : ℝ) (f l : Car) (st : State) (a : Control) (t : ℝ) :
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
    · obtain ⟨hLead, hFollower⟩ := mem_llcController_iff.mp hu
      have hStart := SemanticODE.evolveSemantic_domain_at_start _ _ hOutside
      have hBrake := hFollower.resolve_right (fun h => llcOutside_not_safe hStart.1 h.2)
      exact llcBraking_preservesRegion hInvariant.1 hLead.1 hBrake _ hInvariant.2 result hOutside

/-- The generated MPC model inherits weak position order from the event model. -/
@[spec] theorem llcMPC_safe (A B : ℝ) (maxDelay : PosReal) (f l : Car) (st : State) :
    ⦃0 < B ∧ (llcRegions B f l).eventRegion st⦄
      (llcMPC A B maxDelay f l).program st
    ⦃fun ((x, _), _, _) => x f ≤ x l⦄ := by
  apply Triple.iff.mpr
  intro ⟨hB, hRegion⟩ result hRun
  exact (llcEvent_safe A B f l st default 0).le_wp ⟨hB, hRegion⟩ result
    (llcMPC_refines_llcEvent A B maxDelay f l st hRegion hRun)

/-- The concrete timed model inherits weak position order through MPC refinement from `Safe`. -/
@[spec] theorem llcTimed_safe (A B : ℝ) (maxDelay : PosReal) (f l : Car) (st : State) :
    ⦃0 ≤ A ∧ 0 < B ∧ Safe B f l st⦄
      (llcTimed A B maxDelay f l).program st
    ⦃fun ((x, _), _, _) => x f ≤ x l⦄ := by
  apply Triple.iff.mpr
  intro ⟨hA, hB, hSafe⟩ result hRun
  exact (llcMPC_safe A B maxDelay f l st).le_wp ⟨hB, hSafe.1.le, hSafe.2.le⟩ result
    (llcTimed_refines_llcMPC A B hA hB maxDelay f l st hSafe hRun)

/-! ### Decorator Demo (`@[event_triggered]` / `@[time_triggered]`) -/

/-- Event-triggered LLC with separate `(x, v)` inputs and a state-only return.
`@[event_triggered]` generates `llcEventHP.model` and `llcEventHP.eq_program`. -/
@[event_triggered (bounds := 0 ≤ A ∧ 0 < B)]
def llcEventHP (A B : ℝ) (f l : Car) (x v : Car → ℝ) : SetM State := do
  let eventRegion (x v : Car → ℝ) := x f ≤ x l ∧ x f + v f ^ 2 / (2 * B) ≤ x l + v l ^ 2 / (2 * B)
  let mut (x, v) := (x, v)
  let n ← choose ℕ
  for _ in [:n] do
    let a ← llcController A B f l (Safe B f l) (x, v)
    ((x, v), _) ← evolve (ode := ((llcPlant f l).dynamics a, timeODE))
                         (domain := fun ((x, v), _) =>
                           eventRegion x v ∧ (llcPlant f l).domain (x, v))
                         ((x, v), 0)
                  <|>
                  evolve (ode := ((llcPlant f l).dynamics a, timeODE))
                         (domain := fun ((x, v), _) =>
                           closedComplement (fun (x, v) => eventRegion x v) (x, v) ∧
                           (llcPlant f l).domain (x, v))
                         ((x, v), 0)
  return (x, v)

/-- Time-triggered LLC written directly in imperative `do` notation.
`@[time_triggered]` generates `llcTimedHP.model` and `llcTimedHP.eq_program`. -/
@[time_triggered (bounds := 0 ≤ A ∧ 0 < B)]
def llcTimedHP (A B : ℝ) (maxDelay : PosReal) (f l : Car) (x v : Car → ℝ) : SetM State := do
  let mut (x, v) := (x, v)
  let n ← choose ℕ
  for _ in [:n] do
    let a ← llcController A B f l (Safe_ε A B maxDelay f l) (x, v)
    ((x, v), _) ← evolve (ode := ((llcPlant f l).dynamics a, timeODE))
                         (domain := fun ((x, v), t) =>
                           t ≤ maxDelay ∧ (llcPlant f l).domain (x, v))
                         ((x, v), 0)
  return (x, v)

#show_model llcTimedHP

#check llcTimedHP.eq_program

/-- The imperative timed program inherits weak position order by its generated program equality. -/
@[spec] theorem llcTimedHP_safe (A B : ℝ) (maxDelay : PosReal) (f l : Car) (x v : Car → ℝ) :
    ⦃0 ≤ A ∧ 0 < B ∧ Safe B f l (x, v)⦄
      llcTimedHP A B maxDelay f l x v
    ⦃fun (x, _) => x f ≤ x l⦄ := by
  rw [llcTimedHP.eq_program]
  apply Triple.iff.mpr
  intro hPre result hRun
  change result ∈ Prod.fst '' SetM.run ((llcTimed A B maxDelay f l).program (x, v)) at hRun
  obtain ⟨fullResult, hFullRun, rfl⟩ := hRun
  exact (llcTimed_safe A B maxDelay f l (x, v)).le_wp hPre fullResult hFullRun

/-- The auto-generated `llcEventHP.model` immediately supports Layer 2 `toMPC`. -/
def llcHP_MPC (A B : ℝ) (maxDelay : PosReal) (f l : Car) : MPCModel (llcPlant f l) :=
  (llcEventHP.model A B f l).toMPC maxDelay

#show_hp llcHP_MPC

end FM11.EventAndTime
