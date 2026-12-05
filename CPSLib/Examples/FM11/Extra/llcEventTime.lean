import CPSLib.Stdlib.ModelFacts
import CPSLib.Tactic.OdeDeriv
import CPSLib.Tactic.ShowHP

/-!
# Event- and time-triggered local lane control (FM11)

A follower `f` behind a leader `l` on one lane, as an event-triggered and a time-triggered model
of `CPSLib.Stdlib.Models`.

- There is no context, so `K` is `Unit`.
- The controller is one decision, `llcController`: the follower brakes, accelerates behind the
  guard, or stays stopped at standstill. The last option is the third branch of `FM11.f_ctrl`.
  `mem_llcController` lists what it may command.
- Both models wrap the same controller: the event-triggered one guards acceleration with `Safe`,
  the time-triggered one with `Safe_ε` and a period `ε`.

The models come first; the results follow in `CPSLib.Llc.Proofs`, each obtained from a generic
theorem of `ModelFacts.lean`:
- `llcEvent_safe` from `SimpleEventTriggeredModel.Safety`. A guarded acceleration needs no flow
  argument, because it is only issued strictly inside the event region.
- `llcTimed_safe` from `SimpleTimeTriggeredModel.Safety`.
- `llcTimed_refines_llcEvent` from `SimpleTimeTriggeredModel.refines_event`.
- `llcTimed_hasProgress`: this pair has no time-lock. Without the third branch, a stopped
  follower close behind a stopped leader could only brake, and then no time could pass.
- `llcTimed_diverges`: runs reach every time. A braking cycle can be arbitrarily short, since it
  ends when the follower stops, but within two cycles a full period passes.
- `llcTimed_guardNeeded`: the response-time guard is needed (`ControllerNeeded` against the
  unguarded controller). Without it, coasting close behind a stopped leader is unsafe.
- `llcTimed_verified`: the claim that combines them. Its precondition is `Safe` together with the
  plant's domain: from a safe state with a reversing leader no decision can be carried out.
-/

noncomputable section

open CPSLib

namespace CPSLib.Llc

abbrev Car := ℕ
abbrev Pos := (Car → ℝ) -- x
abbrev Vel := (Car → ℝ) -- v
abbrev OdeSt := Pos × Vel
abbrev Acc := Car → ℝ -- a
abbrev Qode := Set Car × (OdeSt → OdeSt)

/-! ### Specifications

Predicates on the whole state `(x, v)`: positions and velocities of all cars. -/

/-- The follower is behind the leader. -/
def Behind (f l : Car) : OdeSt → Prop
  | (x, _) => x f ≤ x l

/-- Strict safety (Model 8, eq. (6.11)): the follower is behind the leader, and braking with
`B` it stops before the point where the leader can stop. -/
def Safe (B : ℝ) (f l : Car) : OdeSt → Prop
  | (x, v) => x f < x l ∧ x f + v f ^ 2 / (2 * B) < x l + v l ^ 2 / (2 * B)

/-- The response-time guard (Model 9, eq. (6.21)): `Safe` with room for accelerating with `A`
for one period `ε`. -/
def Safe_ε (A B : ℝ) (ε : PosReal) (f l : Car) : OdeSt → Prop
  | (x, v) => x f + v f ^ 2 / (2 * B) + (A / B + 1) * (A / 2 * ε ^ 2 + ε * v f) <
      x l + v l ^ 2 / (2 * B)

/-! ### The models -/

/-- Follower `f` and leader `l` moving forward: `x' = v`, `v' = a`. -/
def llcPlant (f l : Car) : Plant Unit OdeSt Acc Qode where
  dynamics _ a := ({f, l}, fun (_, v) => (v, a))
  domain _ := fun (_, v) => 0 ≤ v f ∧ 0 ≤ v l

/-- The event region for lane control: the weak order of positions and stopping points. -/
def llcEventRegion (B : ℝ) (f l : Car) : OdeSt → Prop := fun (x, v) =>
  x f ≤ x l ∧ x f + v f ^ 2 / (2 * B) ≤ x l + v l ^ 2 / (2 * B)

/-- Readable imperative lane controller, parameterized by the guard on accelerating. The leader
does anything admissible. The follower brakes, accelerates within its limits when `guard`
holds, or stays stopped at standstill (the third branch of `FM11.f_ctrl`). -/
def llcController (A B : ℝ) (f l : Car) (guard : OdeSt → Prop) (x v : Car → ℝ) := do
  let al ← chooseFrom {al : ℝ | -B ≤ al ∧ al ≤ A}
  let af ←
    (do return -B)
    <|>
    (do
      ensure (guard (x, v))
      chooseFrom {af : ℝ | -B ≤ af ∧ af ≤ A})
    <|>
    (do
      ensure (v f = 0)
      return 0)
  let a ← chooseFrom {a : Car → ℝ | a l = al ∧ a f = af}
  return a

/-- Event-triggered lane control. The parameter facts are arguments, so the model exists only
for valid parameters. -/
def llcEvent (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (f l : Car) :
    SimpleEventTriggeredModel (llcPlant f l) Unit where
  -- beyond defaults to the closure of the complement; closedness and coverage are automatic
  events _ _ := llcEventRegion B f l
  controller _ _ := fun (x, v) _ => llcController A B f l (Safe B f l) x v
  controller_total := by controller_total

/-- Time-triggered lane control: the same controller with the response-time guard, deciding at
least every `ε`. -/
def llcTimed (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (ε : PosReal) (f l : Car) :
    SimpleTimeTriggeredModel (llcPlant f l) where
  period := ε
  controller _ _ := fun (x, v) _ => llcController A B f l (Safe_ε A B ε f l) x v
  controller_total := by controller_total

#show_hp llcEvent

#show_hp llcTimed

/-- The controller without its response-time guard. -/
def llcUnguarded (A B : ℝ) (f l : Car) : Controller Unit OdeSt Acc :=
  fun _ _ (x, v) _ => llcController A B f l (fun _ => True) x v

/-! ## Proofs -/

namespace Proofs

/-! ### Safety and refinement -/

private def stopMargin (B : ℝ) (f l : Car) : OdeSt → ℝ :=
  fun (x, v) => (x l + v l ^ 2 / (2 * B)) - (x f + v f ^ 2 / (2 * B))

/-- While the stopping margin stays positive, the follower cannot reach the leader. -/
private theorem staysSafe_of_margin {B : ℝ} (hB : 0 < B) {f l : Car} {ε : PosReal}
    {x v : Car → ℝ} {a : Acc} (hSafe : Safe B f l (x, v))
    (hMargin : (llcPlant f l).StaysIn (fun s => 0 < stopMargin B f l s) ε () a (x, v)) :
    (llcPlant f l).StaysIn (Safe B f l) ε () a (x, v) := by
  unfold Plant.StaysIn at hMargin ⊢
  let ode := ((llcPlant f l).dynamics () a, timeODE)
  let domain : OdeSt × ℝ → Prop := fun (s, t) => t ≤ (ε : ℝ) ∧ (llcPlant f l).domain () s
  let pre : OdeSt × ℝ → Prop := fun (s, t) => s = (x, v) ∧ t = 0
  apply dC (post := fun (s, _) => Safe B f l s) hMargin
  let cutDomain (s : OdeSt × ℝ) := domain s ∧ 0 < stopMargin B f l s.1
  let gap : OdeSt × ℝ → ℝ := fun ((x', _), _) => x' f - x' l
  let gap' : OdeSt × ℝ → ℝ := fun ((_, v'), _) => v' f - v' l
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

/-- Braking keeps the stopping margin. -/
private theorem margin_brake {B : ℝ} (hB : 0 < B) {f l : Car} {ε : PosReal} {x v : Car → ℝ}
    {a : Acc} (hLead : -B ≤ a l) (hBrake : a f = -B) (hSafe : Safe B f l (x, v)) :
    (llcPlant f l).StaysIn (fun s => 0 < stopMargin B f l s) ε () a (x, v) := by
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  apply (llcPlant f l).staysIn_pos_of_reserve ε (stopMargin B f l)
    (fun _ => 0) (fun ((_, v'), _) => (v' l * (B + a l) - v' f * (B + a f)) / B)
  · ode_deriv [llcPlant, timeODE, stopMargin, divAsMul]
    field_simp [ne_of_gt hB]; ring
  · exact sub_pos.mpr hSafe.2
  · intro ⟨_, v'⟩ _ _ ⟨_, hvl⟩
    dsimp only
    rw [hBrake, add_neg_cancel, mul_zero, sub_zero]
    exact div_nonneg (mul_nonneg hvl (by linarith)) hB.le
  · intro _ _ _ _; exact le_rfl

/-- Any admissible acceleration keeps the stopping margin for one period when the
response-time guard holds. -/
private theorem margin_response {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) {f l : Car} {ε : PosReal}
    {x v : Car → ℝ} {a : Acc} (hLead : -B ≤ a l) (hFollow : a f ≤ A)
    (hResponse : Safe_ε A B ε f l (x, v)) :
    (llcPlant f l).StaysIn (fun s => 0 < stopMargin B f l s) ε () a (x, v) := by
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  apply (llcPlant f l).staysIn_pos_of_reserve ε (stopMargin B f l)
    (fun (s, t) => (A / B + 1) * (A / 2 * (ε - t) ^ 2 + (ε - t) * s.2 f))
    (fun ((_, v'), t) => (v' l * (B + a l) + (A - a f) * (v' f + (A + B) * (ε - t))) / B)
  · ode_deriv [llcPlant, timeODE, stopMargin, divAsMul]
    field_simp [ne_of_gt hB]; ring
  · dsimp [Safe_ε, stopMargin] at hResponse ⊢
    linarith
  · intro ⟨_, v'⟩ t ht ⟨hvf, hvl⟩
    exact div_nonneg (add_nonneg
      (mul_nonneg hvl (by linarith))
      (mul_nonneg (sub_nonneg.mpr hFollow)
        (add_nonneg hvf (mul_nonneg (by positivity) (sub_nonneg.mpr ht))))) hB.le
  · intro ⟨_, v'⟩ t ht ⟨hvf, _⟩
    have hRem := sub_nonneg.mpr ht
    positivity

/-- A stopped follower that stays stopped keeps the stopping margin. -/
private theorem margin_stopped {B : ℝ} (hB : 0 < B) {f l : Car} {ε : PosReal} {x v : Car → ℝ}
    {a : Acc} (hLead : -B ≤ a l) (hStay : a f = 0) (hStop : v f = 0)
    (hSafe : Safe B f l (x, v)) :
    (llcPlant f l).StaysIn (fun s => 0 < stopMargin B f l s) ε () a (x, v) := by
  unfold Plant.StaysIn
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  let ode := ((llcPlant f l).dynamics () a, timeODE)
  let domain : OdeSt × ℝ → Prop := fun (s, t) => t ≤ (ε : ℝ) ∧ (llcPlant f l).domain () s
  let pre : OdeSt × ℝ → Prop := fun (s, t) => s = (x, v) ∧ t = 0
  have hStopped : Ensures (evolve ode domain) pre (fun ((_, v'), _) => v' f = 0) := by
    apply dIeq (σ := OdeSt × ℝ) (fun ((_, v'), _) => v' f) (fun _ => a f)
    · ode_deriv [ode, llcPlant, timeODE]
    · rintro ⟨s, t⟩ ⟨rfl, rfl⟩
      exact hStop
    · intro _ _
      exact hStay
  apply dC (post := fun (s, _) => 0 < stopMargin B f l s) hStopped
  apply dIgt (σ := OdeSt × ℝ) (fun (s, _) => stopMargin B f l s)
    (fun ((_, v'), _) => (v' l * (B + a l) - v' f * (B + a f)) / B)
  · ode_deriv [ode, llcPlant, timeODE, stopMargin, divAsMul]
    field_simp [ne_of_gt hB]; ring
  · rintro ⟨s, t⟩ ⟨rfl, rfl⟩
    exact sub_pos.mpr hSafe.2
  · rintro ⟨⟨_, v'⟩, _⟩ ⟨⟨_, _, hvl⟩, hvf0⟩
    dsimp only at hvf0 ⊢
    rw [hvf0, zero_mul, sub_zero]
    exact div_nonneg (mul_nonneg hvl (by linarith)) hB.le

/-- What lane control may command. -/
theorem mem_llcController {A B : ℝ} {f l : Car} {guard : OdeSt → Prop} {x v a : Car → ℝ} :
    a ∈ SetM.run (llcController A B f l guard x v) ↔
      (-B ≤ a l ∧ a l ≤ A) ∧
        (a f = -B ∨ (guard (x, v) ∧ -B ≤ a f ∧ a f ≤ A) ∨ (v f = 0 ∧ a f = 0)) := by
  simp only [llcController, mem_run_bind, mem_run_chooseFrom, mem_run_orElse, mem_run_pure,
    mem_run_ensure, Set.mem_ofPred_eq, exists_const]
  constructor
  · rintro ⟨al, hal, af, haf, rfl, rfl⟩
    exact ⟨hal, haf⟩
  · rintro ⟨hal, haf⟩
    exact ⟨a l, hal, a f, haf, rfl, rfl⟩

/-- The safety argument of the time-triggered pair. The environment obligation is discharged
by default; the controller obligation splits into the three commands. -/
theorem llcTimed_safety (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (ε : PosReal) (f l : Car) :
    (llcTimed A B hA hB ε f l).Safety (fun _ _ => Safe B f l) where
  controller := by
    rintro ⟨⟩ u ⟨x, v⟩ _ hSafe a ha
    obtain ⟨hLead, hFollow⟩ := mem_llcController.mp ha
    rcases hFollow with hBrake | ⟨hResponse, hBounds⟩ | ⟨hStop, hZero⟩
    · exact staysSafe_of_margin hB hSafe (margin_brake hB hLead.1 hBrake hSafe)
    · exact staysSafe_of_margin hB hSafe
        (margin_response hA hB hLead.1 hBounds.2 hResponse)
    · exact staysSafe_of_margin hB hSafe (margin_stopped hB hLead.1 hZero hStop hSafe)

/-- Every run of the time-triggered pair from a safe state stays safe. -/
theorem llcTimed_safe (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (ε : PosReal) (f l : Car)
    (c : Config Unit Acc OdeSt) (hSafe : Safe B f l c.state) :
    ∀ y ∈ SetM.run ((llcTimed A B hA hB ε f l).program c), Safe B f l y.state :=
  (llcTimed_safety A B hA hB ε f l).ensures c hSafe

/-- The time-triggered pair refines the event-triggered one from a safe state. -/
theorem llcTimed_refines_llcEvent (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (ε : PosReal)
    (f l : Car) (c : Config Unit Acc OdeSt) (hSafe : Safe B f l c.state) :
    SetM.run ((llcTimed A B hA hB ε f l).program c) ⊆
      SetM.run ((llcEvent A B hA hB f l).program c) := by
  refine (llcTimed A B hA hB ε f l).refines_event (llcEvent A B hA hB f l)
    (llcTimed_safety A B hA hB ε f l) ?_ (fun _ _ _ _ => subset_rfl) ?_ (fun _ _ _ => rfl)
    c hSafe
  · rintro ⟨⟩ _ ⟨x, v⟩ ⟨h1, h2⟩ ⟨⟩
    exact ⟨h1.le, h2.le⟩
  · rintro ⟨⟩ u ⟨x, v⟩ _ hSafe' a ha
    obtain ⟨hLead, hFollow⟩ := mem_llcController.mp ha
    refine mem_llcController.mpr ⟨hLead, ?_⟩
    rcases hFollow with hBrake | ⟨_, hBounds⟩ | hStop
    · exact Or.inl hBrake
    · exact Or.inr (Or.inl ⟨hSafe', hBounds⟩)
    · exact Or.inr (Or.inr hStop)

/-! ### Safety of the event-triggered model -/

/-- In the closed complement of the event region the follower is not strictly safe. -/
private theorem outside_not_safe {B : ℝ} {f l : Car} {x v : Car → ℝ}
    (hOutside : (x, v) ∈ closure {s | ¬ llcEventRegion B f l s}) : ¬ Safe B f l (x, v) := by
  have hOpen : IsOpen {st : OdeSt | Safe B f l st} := by
    have hPosition (i : Car) : Continuous (fun st : OdeSt => st.1 i) := by fun_prop
    have hStopping (i : Car) :
        Continuous (fun st : OdeSt => st.1 i + st.2 i ^ 2 / (2 * B)) := by fun_prop
    exact (isOpen_lt (hPosition f) (hPosition l)).inter
      (isOpen_lt (hStopping f) (hStopping l))
  have hSubset : {st : OdeSt | ¬ llcEventRegion B f l st} ⊆
      {st : OdeSt | Safe B f l st}ᶜ := by
    intro st hNot hSafe
    exact hNot ⟨hSafe.1.le, hSafe.2.le⟩
  exact closure_minimal hSubset hOpen.isClosed_compl hOutside

/-- While the stopping margin stays nonnegative, a flow along the boundary keeps the weak
order. -/
private theorem keepsRegion_of_margin {B : ℝ} (hB : 0 < B) {f l : Car} {a : Acc}
    {x v : Car → ℝ} (hStart : llcEventRegion B f l (x, v))
    (hMargin : Ensures (evolve ((llcPlant f l).dynamics () a)
        (fun s => s ∈ closure {s' | ¬ llcEventRegion B f l s'} ∧
          (llcPlant f l).domain () s))
      (fun s => s = (x, v)) (fun s => 0 ≤ stopMargin B f l s)) :
    Ensures (evolve ((llcPlant f l).dynamics () a)
        (fun s => s ∈ closure {s' | ¬ llcEventRegion B f l s'} ∧
          (llcPlant f l).domain () s))
      (fun s => s = (x, v)) (llcEventRegion B f l) := by
  let ode := (llcPlant f l).dynamics () a
  let domain : OdeSt → Prop := fun s =>
    s ∈ closure {s' | ¬ llcEventRegion B f l s'} ∧ (llcPlant f l).domain () s
  let pre : OdeSt → Prop := fun s => s = (x, v)
  apply dC (post := llcEventRegion B f l) hMargin
  let cutDomain (s : OdeSt) := domain s ∧ 0 ≤ stopMargin B f l s
  -- Apply the strict no-crossing rule with an arbitrary positive position offset.
  have hOrder (offset : ℝ) (hOffset : 0 < offset) :
      Ensures (evolve ode cutDomain) pre (fun (x', _) => x' f - x' l - offset < 0) := by
    apply noCrossing (σ := OdeSt) (fun (x', _) => x' f - x' l - offset)
      (fun (_, v') => v' f - v' l)
    · ode_deriv [ode, llcPlant]
    · rintro s rfl
      exact sub_neg.mpr ((sub_nonpos.mpr hStart.1).trans_lt hOffset)
    · rintro ⟨x', v'⟩ ⟨⟨_, hvf, hvl⟩, hMargin'⟩ hGap
      apply sub_neg.mpr
      by_contra! hSpeed
      have hSq := sq_le_sq' (by linarith : -v' f ≤ v' l) hSpeed
      have hStopping := div_le_div_of_nonneg_right hSq (show 0 ≤ 2 * B by positivity)
      dsimp [stopMargin] at hMargin'
      linarith
  rintro initial hInitial ⟨x', v'⟩ hFinal
  have hStop : Ensures (evolve ode cutDomain) pre (fun st => 0 ≤ stopMargin B f l st) :=
    dW fun _ h => h.2
  have hStopFinal := hStop initial hInitial _ hFinal
  dsimp only [stopMargin] at hStopFinal
  refine ⟨?_, by linarith⟩
  by_contra! hGap
  have h := hOrder (x' f - x' l) (sub_pos.mpr hGap) initial hInitial _ hFinal
  exact lt_irrefl _ (by simpa only [sub_self] using h)

/-- Braking keeps the stopping margin nonnegative. -/
private theorem weakMargin_brake {B : ℝ} (hB : 0 < B) {f l : Car} {a : Acc}
    {x v : Car → ℝ} (hLead : -B ≤ a l) (hBrake : a f = -B)
    (hStart : llcEventRegion B f l (x, v)) :
    Ensures (evolve ((llcPlant f l).dynamics () a)
        (fun s => s ∈ closure {s' | ¬ llcEventRegion B f l s'} ∧
          (llcPlant f l).domain () s))
      (fun s => s = (x, v)) (fun s => 0 ≤ stopMargin B f l s) := by
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  apply dIge (σ := OdeSt) (stopMargin B f l)
    (fun (_, v') => (v' l * (B + a l) - v' f * (B + a f)) / B)
  · ode_deriv [llcPlant, stopMargin, divAsMul]
    field_simp [ne_of_gt hB]; ring
  · rintro s rfl
    exact sub_nonneg.mpr hStart.2
  · rintro ⟨_, v'⟩ ⟨_, _, hvl⟩
    dsimp only
    rw [hBrake, add_neg_cancel, mul_zero, sub_zero]
    exact div_nonneg (mul_nonneg hvl (by linarith)) hB.le

/-- A stopped follower that stays stopped keeps the stopping margin nonnegative. -/
private theorem weakMargin_stopped {B : ℝ} (hB : 0 < B) {f l : Car} {a : Acc}
    {x v : Car → ℝ} (hLead : -B ≤ a l) (hStay : a f = 0) (hStop : v f = 0)
    (hStart : llcEventRegion B f l (x, v)) :
    Ensures (evolve ((llcPlant f l).dynamics () a)
        (fun s => s ∈ closure {s' | ¬ llcEventRegion B f l s'} ∧
          (llcPlant f l).domain () s))
      (fun s => s = (x, v)) (fun s => 0 ≤ stopMargin B f l s) := by
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  have hStopped : Ensures (evolve ((llcPlant f l).dynamics () a)
        (fun s => s ∈ closure {s' | ¬ llcEventRegion B f l s'} ∧
          (llcPlant f l).domain () s))
      (fun s => s = (x, v)) (fun (_, v') => v' f = 0) := by
    apply dIeq (σ := OdeSt) (fun (_, v') => v' f) (fun _ => a f)
    · ode_deriv [llcPlant]
    · rintro s rfl
      exact hStop
    · intro _ _
      exact hStay
  apply dC (post := fun s => 0 ≤ stopMargin B f l s) hStopped
  apply dIge (σ := OdeSt) (stopMargin B f l)
    (fun (_, v') => (v' l * (B + a l) - v' f * (B + a f)) / B)
  · ode_deriv [llcPlant, stopMargin, divAsMul]
    field_simp [ne_of_gt hB]; ring
  · rintro s rfl
    exact sub_nonneg.mpr hStart.2
  · rintro ⟨_, v'⟩ ⟨⟨_, _, hvl⟩, hvf0⟩
    dsimp only at hvf0 ⊢
    rw [hvf0, zero_mul, sub_zero]
    exact div_nonneg (mul_nonneg hvl (by linarith)) hB.le

/-- The safety argument of the event-triggered model. A guarded acceleration is only issued
strictly inside the event region, so it needs no flow argument. -/
theorem llcEvent_safety (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (f l : Car) :
    (llcEvent A B hA hB f l).Safety where
  controller := by
    rintro ⟨⟩ u ⟨x, v⟩ _ hInside a ha ⟨⟩
    have hRegion : llcEventRegion B f l (x, v) := hInside ()
    obtain ⟨hLead, hFollow⟩ := mem_llcController.mp ha
    rcases hFollow with hBrake | ⟨hSafe, _⟩ | ⟨hStop, hZero⟩
    · exact keepsRegion_of_margin hB hRegion (weakMargin_brake hB hLead.1 hBrake hRegion)
    · exact (llcEvent A B hA hB f l).keepsRegion_of_inside () () a (x, v)
        fun hOutside => outside_not_safe hOutside hSafe
    · exact keepsRegion_of_margin hB hRegion
        (weakMargin_stopped hB hLead.1 hZero hStop hRegion)

/-- Every run of the event-triggered model from the event region keeps the weak order. -/
theorem llcEvent_safe (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (f l : Car)
    (c : Config Unit Acc OdeSt) (hRegion : llcEventRegion B f l c.state) :
    ∀ y ∈ SetM.run ((llcEvent A B hA hB f l).program c), Behind f l y.state :=
  fun y hy => ((llcEvent_safety A B hA hB f l).ensures c (fun _ => hRegion) y hy ()).1

/-! ### Progress -/

/-- The repaired pair has no time-lock: wherever the plant is defined, positive time can pass. -/
theorem llcTimed_hasProgress (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (ε : PosReal) (f l : Car) :
    ∀ x, (llcPlant f l).domain x.context x.state → (llcTimed A B hA hB ε f l).HasProgress x := by
  apply SimpleTimeTriggeredModel.hasProgress_of_evolution
  rintro ⟨⟩ u ⟨x, v⟩ _ ⟨hvf, hvl⟩
  refine ⟨(), Set.mem_singleton _, ?_⟩
  by_cases hstop : v f = 0
  · refine ⟨fun _ => 0,
      mem_llcController.mpr
        ⟨⟨by show -B ≤ 0; linarith, hA⟩, Or.inr (Or.inr ⟨hstop, rfl⟩)⟩,
      ε, ε.2, le_rfl, _,
      constantAcceleration_evolution _ (fun _ => 0) x v _ ε fun t _ => ?_⟩
    simpa using ⟨hvf, hvl⟩
  · have hvf' : 0 < v f := lt_of_le_of_ne hvf (Ne.symm hstop)
    refine ⟨fun i => if i = f then -B else 0,
      mem_llcController.mpr ⟨⟨?_, ?_⟩, Or.inl (by simp)⟩,
      min ε (v f / B), lt_min ε.2 (div_pos hvf' hB), min_le_left _ _, _,
      constantAcceleration_evolution _ (fun i => if i = f then -B else 0) x v _ _
        fun t ht => ?_⟩
    · show -B ≤ if l = f then -B else 0
      split_ifs <;> linarith
    · show (if l = f then -B else 0) ≤ A
      split_ifs <;> linarith
    · have ht' : t ≤ v f / B := ht.2.trans (min_le_right _ _)
      have hBt : B * t ≤ v f := by
        rw [le_div_iff₀ hB] at ht'
        linarith
      refine ⟨by simp only [ite_true]; linarith, ?_⟩
      by_cases hlf : l = f
      · subst hlf
        simp only [ite_true]
        linarith
      · simp only [hlf, ite_false, zero_mul, add_zero]
        exact hvl

/-! ### Divergence -/

/-- A stopped follower stays stopped for a full period. -/
private theorem llcTimed_stay_step (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (ε : PosReal)
    (f l : Car) (u : Acc) (x v : Car → ℝ) (t : ℝ) (hvf : v f = 0) (hvl : 0 ≤ v l) :
    ∃ y ∈ SetM.run ((llcTimed A B hA hB ε f l).step ⟨(), u, (x, v), t⟩),
      t + ε ≤ y.time := by
  refine ⟨_, (llcTimed A B hA hB ε f l).mem_step_of_evolution _ (k := ()) (c := fun _ => 0)
    (Set.mem_singleton _)
    (mem_llcController.mpr
      ⟨⟨by show -B ≤ 0; linarith, hA⟩, Or.inr (Or.inr ⟨hvf, rfl⟩)⟩)
    ε.2.le le_rfl
    (constantAcceleration_evolution _ (fun _ => 0) x v _ ε fun _ _ => ?_), le_rfl⟩
  simp [llcPlant, hvf, hvl]

/-- A moving follower brakes until it stops or the period ends. -/
private theorem llcTimed_brake_step (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (ε : PosReal)
    (f l : Car) (u : Acc) (x v : Car → ℝ) (t : ℝ) (hvf : 0 < v f) (hvl : 0 ≤ v l) :
    let a : Acc := fun i => if i = f then -B else 0
    let d := min (ε : ℝ) (v f / B)
    ⟨(), a, ((fun i => x i + v i * d + a i * d ^ 2 / 2), (fun i => v i + a i * d)), t + d⟩ ∈
      SetM.run ((llcTimed A B hA hB ε f l).step ⟨(), u, (x, v), t⟩) := by
  intro a d
  have ha : a ∈ SetM.run ((llcTimed A B hA hB ε f l).controller () u (x, v) t) := by
    refine mem_llcController.mpr ⟨⟨?_, ?_⟩, Or.inl (by simp [a])⟩
    · change -B ≤ if l = f then -B else 0
      split_ifs <;> linarith
    · change (if l = f then -B else 0) ≤ A
      split_ifs <;> linarith
  have hEvol := constantAcceleration_evolution ({f, l} : Set Car) a x v
    ((llcPlant f l).domain ()) d fun s hs => by
      have hs' : s ≤ v f / B := hs.2.trans (min_le_right _ _)
      have hBs : B * s ≤ v f := by
        rw [le_div_iff₀ hB] at hs'
        linarith
      refine ⟨by simp only [a, ite_true]; linarith, ?_⟩
      by_cases hlf : l = f
      · subst hlf
        simp only [a, ite_true]
        linarith
      · simp only [a, hlf, ite_false, zero_mul, add_zero]
        exact hvl
  exact (llcTimed A B hA hB ε f l).mem_step_of_evolution ⟨(), u, (x, v), t⟩
    (Set.mem_singleton _) ha (le_min ε.2.le (div_pos hvf hB).le) (min_le_left _ _) hEvol

/-- Runs of the time-triggered pair reach every time: within two cycles a full period passes. -/
theorem llcTimed_diverges (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (ε : PosReal) (f l : Car) :
    ∀ x, (llcPlant f l).domain x.context x.state → (llcTimed A B hA hB ε f l).Diverges x := by
  let m := llcTimed A B hA hB ε f l
  apply SimpleTimeTriggeredModel.diverges_of_uniform _ ε.2
  rintro ⟨⟨⟩, u, ⟨x, v⟩, t⟩ ⟨hvf, hvl⟩
  have hOne : ∀ y ∈ SetM.run (m.step ⟨(), u, (x, v), t⟩),
      y ∈ SetM.run (m.program ⟨(), u, (x, v), t⟩) :=
    fun y hy => m.mem_program_step (m.mem_program_self _) hy
  by_cases hstop : v f = 0
  · obtain ⟨y, hy, hTime⟩ := llcTimed_stay_step A B hA hB ε f l u x v t hstop hvl
    exact ⟨y, hOne y hy, hTime⟩
  have hvf' : 0 < v f := lt_of_le_of_ne hvf (Ne.symm hstop)
  let a : Acc := fun i => if i = f then -B else 0
  let d := min (ε : ℝ) (v f / B)
  let x' : Car → ℝ := fun i => x i + v i * d + a i * d ^ 2 / 2
  let v' : Car → ℝ := fun i => v i + a i * d
  have hBrake : (⟨(), a, (x', v'), t + d⟩ : Config Unit Acc OdeSt) ∈
      SetM.run (m.step ⟨(), u, (x, v), t⟩) :=
    llcTimed_brake_step A B hA hB ε f l u x v t hvf' hvl
  by_cases hLong : (ε : ℝ) ≤ v f / B
  · refine ⟨_, hOne _ hBrake, ?_⟩
    simp only [d, min_eq_left hLong, le_refl]
  -- The follower stops before the period ends; then it stays stopped for a full period.
  have hd : d = v f / B := min_eq_right (le_of_not_ge hLong)
  have hv'f : v' f = 0 := by
    simp only [v', a, ite_true, hd]
    field_simp
    ring
  have hv'l : 0 ≤ v' l := (m.step_domain _ _ hBrake).2
  obtain ⟨z, hz, hTime⟩ := llcTimed_stay_step A B hA hB ε f l a x' v' (t + d) hv'f hv'l
  refine ⟨z, m.mem_program_step (hOne _ hBrake) hz, ?_⟩
  have : 0 ≤ d := by rw [hd]; exact (div_pos hvf' hB).le
  linarith

/-! ### The guard is needed -/

/-- Without the response-time guard lane control is unsafe: a follower at speed 1, whose
stopping point is `ε / 2` short of a stopped leader, may coast for one period. -/
theorem llcTimed_guardNeeded (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (ε : PosReal) {f l : Car}
    (hfl : f ≠ l) :
    (llcTimed A B hA hB ε f l).ControllerNeeded
      (fun x => Safe B f l x.state ∧ (llcPlant f l).domain x.context x.state)
      (fun x => Safe B f l x.state)
      (relaxed := llcUnguarded A B f l) := by
  refine ⟨?_, ?_⟩
  -- Dropping the guard only adds decisions.
  · rintro ⟨⟩ u ⟨x, v⟩ _ a ha
    change a ∈ SetM.run (llcController A B f l (Safe_ε A B ε f l) x v) at ha
    change a ∈ SetM.run (llcController A B f l (fun _ => True) x v)
    obtain ⟨hLead, hFollow⟩ := mem_llcController.mp ha
    refine mem_llcController.mpr ⟨hLead, ?_⟩
    rcases hFollow with hBrake | ⟨_, hBounds⟩ | hStop
    · exact Or.inl hBrake
    · exact Or.inr (Or.inl ⟨trivial, hBounds⟩)
    · exact Or.inr (Or.inr hStop)
  have hε : (0 : ℝ) < ε := ε.2
  have hBinv : 0 < B⁻¹ := inv_pos.mpr hB
  let x : Car → ℝ := fun i => if i = l then 1 / (2 * B) + ε / 2 else 0
  let v : Car → ℝ := fun i => if i = l then 0 else 1
  let a : Acc := fun _ => 0
  have hxf : x f = 0 := by simp [x, hfl]
  have hxl : x l = 1 / (2 * B) + ε / 2 := by simp [x]
  have hvf : v f = 1 := by simp [v, hfl]
  have hvl : v l = 0 := by simp [v]
  let m : SimpleTimeTriggeredModel (llcPlant f l) := { llcTimed A B hA hB ε f l with
    controller := llcUnguarded A B f l
    controller_total := by controller_total }
  let x₀ : Config Unit Acc OdeSt := ⟨(), a, (x, v), 0⟩
  -- Coasting for a full period.
  have hEvol := constantAcceleration_evolution ({f, l} : Set Car) a x v
    ((llcPlant f l).domain ()) ε fun t _ => by
      refine ⟨?_, ?_⟩
      · change 0 ≤ v f + a f * t
        simp [a, hvf]
      · change 0 ≤ v l + a l * t
        simp [a, hvl]
  have ha : a ∈ SetM.run (m.controller () a (x, v) 0) := by
    change a ∈ SetM.run (llcController A B f l (fun _ => True) x v)
    exact mem_llcController.mpr ⟨⟨by change -B ≤ 0; linarith, hA⟩,
      Or.inr (Or.inl ⟨trivial, by change -B ≤ 0; linarith, hA⟩)⟩
  have hRun := m.mem_program_step (m.mem_program_self x₀)
    (m.mem_step_of_evolution x₀ (Set.mem_singleton _) ha hε.le le_rfl hEvol)
  refine ⟨x₀, ⟨?_, ?_⟩, _, hRun, ?_⟩
  · change Safe B f l (x, v)
    dsimp only [Safe]
    rw [hxf, hxl, hvf, hvl]
    constructor <;> norm_num <;> linarith
  · change 0 ≤ v f ∧ 0 ≤ v l
    rw [hvf, hvl]
    norm_num
  · intro hSafe
    change Safe B f l ((fun i => x i + v i * ε + a i * (ε : ℝ) ^ 2 / 2),
      (fun i => v i + a i * ε)) at hSafe
    dsimp only [Safe] at hSafe
    simp only [hxf, hxl, hvf, hvl, a] at hSafe
    norm_num at hSafe
    linarith [hSafe.2]

/-! ### The verified claim -/

/-- The safety argument of the time-triggered pair, with the plant's domain added to `Safe`. -/
theorem llcTimed_safety_domain (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (ε : PosReal)
    (f l : Car) :
    (llcTimed A B hA hB ε f l).Safety
      (fun k _ s => Safe B f l s ∧ (llcPlant f l).domain k s) :=
  (llcTimed_safety A B hA hB ε f l).and_domain fun ⟨⟩ _ h ⟨⟩ _ => h

/-- Lane control, verified: from a safe state where both cars move forward, every run stays
safe and, whatever is decided, can go on past every time. -/
theorem llcTimed_verified (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (ε : PosReal) {f l : Car}
    (hfl : f ≠ l) :
    (llcTimed A B hA hB ε f l).Verified
      (fun x => Safe B f l x.state ∧ (llcPlant f l).domain x.context x.state)
      (fun x => Safe B f l x.state) := by
  refine (llcTimed_safety_domain A B hA hB ε f l).verified
    (fun _ _ _ _ h _ _ => h.2) (llcTimed_diverges A B hA hB ε f l)
    (fun _ h => h) (fun _ h => h.1) ?_
  -- Admitted: a stopped follower one unit behind a stopped leader.
  -- Rejected: both cars at the same position, so the follower is not strictly behind.
  let x : Car → ℝ := fun i => if i = l then 1 else 0
  refine ⟨⟨(), fun _ => 0, (x, fun _ => 0), 0⟩, ⟨(), fun _ => 0, (fun _ => 0, fun _ => 0), 0⟩,
    ⟨?_, ?_⟩, fun h => ?_⟩
  · have hxf : x f = 0 := by simp [x, hfl]
    have hxl : x l = 1 := by simp [x]
    dsimp only [Safe]
    rw [hxf, hxl]
    norm_num
  · exact ⟨le_rfl, le_rfl⟩
  · dsimp only [Safe] at h
    exact lt_irrefl _ h.1


/-- The guard is what keeps lane control safe: some safe run reaches a configuration where the
unguarded controller makes a decision the guarded one does not. -/
theorem llcTimed_guard_decides (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (ε : PosReal) {f l : Car}
    (hfl : f ≠ l) :
    ∃ x, (Safe B f l x.state ∧ (llcPlant f l).domain x.context x.state) ∧
      ∃ y ∈ SetM.run ((llcTimed A B hA hB ε f l).program x),
        ∃ k ∈ SetM.run ((llcTimed A B hA hB ε f l).environment y.context y.state),
          ∃ c ∈ SetM.run (llcUnguarded A B f l k y.command y.state y.time),
            c ∉ SetM.run ((llcTimed A B hA hB ε f l).controller k y.command y.state y.time) :=
  (llcTimed_guardNeeded A B hA hB ε hfl).forbidden_decision
    (llcTimed_verified A B hA hB ε hfl).safe

end Proofs

end CPSLib.Llc
