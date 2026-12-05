import CPSLib.Stdlib.ModelFacts
import CPSLib.Tactic.OdeDeriv
import CPSLib.Tactic.ShowHP
import CPSLib.Examples.FM11.Model

/-!
# FM11's local lane control as a time-triggered model

FM11's Model 1 (`FM11.llc`) as a `SimpleTimeTriggeredModel`: the same plant, the same controller and
the same period, so that FM11's safety claim becomes a `Verified` claim about it. Nothing of
`CPSLib.Examples.FM11.Proof` is used.

- The plant is FM11's `motion {f, l}`, `x' = v, v' = a`, inside FM11's evolution domain: both
  cars drive forward. The acceleration is the command, so it stays fixed during a flow, as FM11's
  `a' = 0` keeps it.
- The controller is FM11's: `l_ctrl` and then `f_ctrl`. The follower brakes with any rate in
  `[b, B]`, accelerates when FM11's `Safe_ε` holds, or stays stopped.
- The period is FM11's `ε`.

The model comes first. Its controller has an answer whenever braking is possible, which needs the
characterisation of FM11's controllers (`Proofs.mem_l_ctrl`, `Proofs.mem_f_ctrl`); these are
proved before it. The specification `Following` is FM11's safe following `f.IsBehind l b B x v`.

The proofs follow, in `CPSLib.LlcFM11.Proofs`:
- `llc_outputs_eq_fm11`: the model's runs give exactly FM11's outputs. `(x', v')` is an output
  of `FM11.llc` iff some run of the model from the same start ends with positions `x'` and
  velocities `v'`.
- `llc_verified`: the model is verified with safe following as precondition and postcondition,
  assembled field by field from `llc_safe`, `llc_continues`, `following_satisfiable` and
  `following_falsifiable`.
-/

noncomputable section

open CPSLib

namespace CPSLib.LlcFM11

open FM11

abbrev OdeSt := (Car → ℝ) × (Car → ℝ)
abbrev Acc := Car → ℝ
abbrev Qode := Set Car × (OdeSt → OdeSt)

/-- FM11's `motion {f, l}`: `x' = v`, `v' = a` for the follower and the leader, inside FM11's
evolution domain: both cars drive forward. -/
def llcPlant (f l : Car) : Plant Unit OdeSt Acc Qode where
  dynamics _ a := ({f, l}, fun (_, v) => (v, a))
  domain _ := fun (_, v) => 0 ≤ v f ∧ 0 ≤ v l

/-! ## Obligations of the model

The model needs one fact when it is defined: its controller always has an answer, because the
leader and the follower may always brake. It rests on what FM11's controllers may command. -/

namespace Proofs

theorem mem_run_ite {α : Type} {c : Prop} [Decidable c] {p q : SetM α} {x : α} :
    x ∈ SetM.run (if c then p else q) ↔ (c ∧ x ∈ SetM.run p) ∨ (¬ c ∧ x ∈ SetM.run q) := by
  split_ifs with h <;> simp [h]

/-- What FM11's leader controller may command. -/
theorem mem_l_ctrl {A B : ℝ} {l : Car} {a a' : Car → ℝ} :
    a' ∈ SetM.run (l_ctrl A B l a) ↔
      ∃ al, (-B ≤ al ∧ al ≤ A) ∧ a' = Function.update a l al := by
  simp only [l_ctrl, mem_run_bind, mem_run_choose, true_and, mem_run_ite, mem_run_pure,
    mem_run_abort, false_and, exists_false, and_false, or_false]

/-- What FM11's follower controller may command: brake, accelerate behind `Safe_ε`, or stay
stopped. -/
theorem mem_f_ctrl {A b B ε : ℝ} {f l : Car} {x v a a' : Car → ℝ} :
    a' ∈ SetM.run (f_ctrl A b B ε f l x v a) ↔
      (∃ af, (-B ≤ af ∧ af ≤ -b) ∧ a' = Function.update a f af) ∨
      (Safe_ε A b B ε x v f l ∧ ∃ af, (-B ≤ af ∧ af ≤ A) ∧ a' = Function.update a f af) ∨
      (v f = 0 ∧ a' = Function.update a f 0) := by
  simp only [f_ctrl, mem_run_orElse, mem_run_bind, mem_run_choose, true_and, mem_run_ite,
    mem_run_pure, mem_run_abort, false_and, exists_false, and_false, or_false]

/-- The leader and the follower may always brake. -/
theorem llcController_total {A b B ε : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) (f l : Car)
    (a x v : Car → ℝ) :
    (SetM.run (do
      let a ← l_ctrl A B l a
      f_ctrl A b B ε f l x v a)).Nonempty :=
  ⟨_, (mem_run_bind _ _ _).mpr ⟨_, mem_l_ctrl.mpr ⟨-B, ⟨le_rfl, by linarith⟩, rfl⟩,
    mem_f_ctrl.mpr (Or.inl ⟨-B, ⟨le_rfl, by linarith⟩, rfl⟩)⟩⟩

end Proofs

/-! ## The model -/

/-- FM11's local lane control (Model 1): in every cycle the leader picks an acceleration in
`[-B, A]` (`l_ctrl`), then the follower brakes, accelerates behind `Safe_ε`, or stays stopped
(`f_ctrl`), and the cars move for at most `ε`. The parameter facts are arguments, so the model
exists only for valid parameters. -/
def llc (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) (f l : Car) :
    SimpleTimeTriggeredModel (llcPlant f l) where
  period := ε
  controller _ a := fun (x, v) _ => do
    let a ← l_ctrl A B l a
    f_ctrl A b B ε f l x v a
  controller_total _ a := fun (x, v) _ => Proofs.llcController_total hA hb hbB f l a x v

#show_hp llc

/-- The specification, FM11's safe following on a configuration: the follower `f` is behind the
leader `l` and stops before the leader can, braking with `b` and `B` (`FM11.Car.IsBehind`). -/
def Following (b B : ℝ) (f l : Car) : Config Unit Acc OdeSt → Prop
  | ⟨_, _, (x, v), _⟩ => f.IsBehind l b B x v

/-! ## Proofs -/

namespace Proofs

/-- Strict safe following, the invariant: FM11's `IsBehind` for distinct cars, without the
velocities, which the plant's domain keeps. -/
def Safe (b B : ℝ) (f l : Car) : OdeSt → Prop
  | (x, v) => x f < x l ∧ x f + v f ^ 2 / (2 * b) < x l + v l ^ 2 / (2 * B)

/-- How far the leader's stopping point is ahead of the follower's. -/
def stopMargin (b B : ℝ) (f l : Car) : OdeSt → ℝ :=
  fun (x, v) => (x l + v l ^ 2 / (2 * B)) - (x f + v f ^ 2 / (2 * b))

/-! ### Safety -/

/-- While the stopping margin stays positive, the follower cannot reach the leader. -/
theorem staysSafe_of_margin {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) {f l : Car} {ε : PosReal}
    {x v : Car → ℝ} {a : Acc} (hSafe : Safe b B f l (x, v))
    (hMargin : (llcPlant f l).StaysIn (fun s => 0 < stopMargin b B f l s) ε () a (x, v)) :
    (llcPlant f l).StaysIn (Safe b B f l) ε () a (x, v) := by
  unfold Plant.StaysIn at hMargin ⊢
  let ode := ((llcPlant f l).dynamics () a, timeODE)
  let domain : OdeSt × ℝ → Prop := fun (s, t) => t ≤ (ε : ℝ) ∧ (llcPlant f l).domain () s
  let pre : OdeSt × ℝ → Prop := fun (s, t) => s = (x, v) ∧ t = 0
  apply dC (post := fun (s, _) => Safe b B f l s) hMargin
  let cutDomain (s : OdeSt × ℝ) := domain s ∧ 0 < stopMargin b B f l s.1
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
      have hLeader := div_le_div_of_nonneg_right hSq (show 0 ≤ 2 * B by linarith)
      have hFollower : vt f ^ 2 / (2 * B) ≤ vt f ^ 2 / (2 * b) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
      linarith
  have hPositive : Ensures (evolve ode cutDomain) pre (fun s => 0 < stopMargin b B f l s.1) :=
    dW fun _ h => h.2
  rintro initial hInitial ⟨⟨xEnd, vEnd⟩, clock⟩ hFinal
  exact ⟨sub_neg.mp (hOrder initial hInitial _ hFinal),
    sub_pos.mp (hPositive initial hInitial _ hFinal)⟩

/-- Braking with any rate in `[b, B]` keeps the stopping margin. -/
theorem margin_brake {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) {f l : Car} {ε : PosReal}
    {x v : Car → ℝ} {a : Acc} (hLead : -B ≤ a l) (hBrake : a f ≤ -b)
    (hSafe : Safe b B f l (x, v)) :
    (llcPlant f l).StaysIn (fun s => 0 < stopMargin b B f l s) ε () a (x, v) := by
  have hB : 0 < B := hb.trans_le hbB
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  apply (llcPlant f l).staysIn_pos_of_reserve ε (stopMargin b B f l) (fun _ => 0)
    (fun ((_, v'), _) => v' l * (B + a l) / B + v' f * (-(b + a f)) / b)
  · ode_deriv [llcPlant, timeODE, stopMargin, divAsMul]
    field_simp
    ring
  · exact sub_pos.mpr hSafe.2
  · intro ⟨_, v'⟩ _ _ ⟨hvf, hvl⟩
    exact add_nonneg (div_nonneg (mul_nonneg hvl (by linarith)) hB.le)
      (div_nonneg (mul_nonneg hvf (by linarith)) hb.le)
  · intro _ _ _ _; exact le_rfl

/-- Any admissible acceleration keeps the stopping margin for one period when FM11's
response-time guard `Safe_ε` holds. -/
theorem margin_response {A b B : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) {f l : Car}
    {ε : PosReal} {x v : Car → ℝ} {a : Acc} (hLead : -B ≤ a l) (hFollow : a f ≤ A)
    (hResponse : Safe_ε A b B ε x v f l) :
    (llcPlant f l).StaysIn (fun s => 0 < stopMargin b B f l s) ε () a (x, v) := by
  have hB : 0 < B := hb.trans_le hbB
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  apply (llcPlant f l).staysIn_pos_of_reserve ε (stopMargin b B f l)
    (fun (s, t) => (A / b + 1) * (A / 2 * (ε - t) ^ 2 + (ε - t) * s.2 f))
    (fun ((_, v'), t) => v' l * (B + a l) / B + (A - a f) * (v' f + (A + b) * (ε - t)) / b)
  · ode_deriv [llcPlant, timeODE, stopMargin, divAsMul]
    field_simp
    ring
  · dsimp [Safe_ε, stopMargin] at hResponse ⊢
    linarith
  · intro ⟨_, v'⟩ t ht ⟨hvf, hvl⟩
    exact add_nonneg (div_nonneg (mul_nonneg hvl (by linarith)) hB.le)
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hFollow)
        (add_nonneg hvf (mul_nonneg (by linarith) (sub_nonneg.mpr ht)))) hb.le)
  · intro ⟨_, v'⟩ t ht ⟨hvf, _⟩
    have hRem := sub_nonneg.mpr ht
    positivity

/-- A stopped follower that stays stopped keeps the stopping margin. -/
theorem margin_stopped {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) {f l : Car} {ε : PosReal}
    {x v : Car → ℝ} {a : Acc} (hLead : -B ≤ a l) (hStay : a f = 0) (hStop : v f = 0)
    (hSafe : Safe b B f l (x, v)) :
    (llcPlant f l).StaysIn (fun s => 0 < stopMargin b B f l s) ε () a (x, v) := by
  have hB : 0 < B := hb.trans_le hbB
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
  apply dC (post := fun (s, _) => 0 < stopMargin b B f l s) hStopped
  apply dIgt (σ := OdeSt × ℝ) (fun (s, _) => stopMargin b B f l s)
    (fun ((_, v'), _) => v' l * (B + a l) / B + v' f * (-(b + a f)) / b)
  · ode_deriv [ode, llcPlant, timeODE, stopMargin, divAsMul]
    field_simp
    ring
  · rintro ⟨s, t⟩ ⟨rfl, rfl⟩
    exact sub_pos.mpr hSafe.2
  · rintro ⟨⟨_, v'⟩, _⟩ ⟨⟨_, _, hvl⟩, hvf0⟩
    dsimp only at hvf0 ⊢
    rw [hvf0, zero_mul, zero_div, add_zero]
    exact div_nonneg (mul_nonneg hvl (by linarith)) hB.le

/-- What the model's controller may command: the leader picks `al ∈ [-B, A]`, then the follower
brakes, accelerates behind `Safe_ε`, or stays stopped. -/
theorem mem_controller {A b B : ℝ} {ε : PosReal} {hA : 0 ≤ A} {hb : 0 < b} {hbB : b ≤ B}
    {f l : Car} {u x v a : Car → ℝ} {t : ℝ} :
    a ∈ SetM.run ((llc A b B ε hA hb hbB f l).controller () u (x, v) t) ↔
      ∃ al, (-B ≤ al ∧ al ≤ A) ∧
        a ∈ SetM.run (f_ctrl A b B ε f l x v (Function.update u l al)) := by
  change a ∈ SetM.run (do
    let a ← l_ctrl A B l u
    f_ctrl A b B ε f l x v a) ↔ _
  simp only [mem_run_bind, mem_l_ctrl]
  constructor
  · rintro ⟨_, ⟨al, hal, rfl⟩, ha⟩
    exact ⟨al, hal, ha⟩
  · rintro ⟨al, hal, ha⟩
    exact ⟨_, ⟨al, hal, rfl⟩, ha⟩

/-- The safety argument: every decision keeps `Safe` for one period. For a follower that is its
own leader `Safe` cannot hold, so there is nothing to show. -/
theorem llc_safety (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (f l : Car) : (llc A b B ε hA hb hbB f l).Safety (fun _ _ => Safe b B f l) where
  controller := by
    rintro ⟨⟩ u ⟨x, v⟩ _ hSafe a ha
    by_cases hfl : f = l
    · subst hfl
      exact absurd hSafe.1 (lt_irrefl _)
    obtain ⟨al, hal, ha⟩ := mem_controller.mp ha
    have hLead (af : ℝ) : -B ≤ Function.update (Function.update u l al) f af l := by
      rw [Function.update_of_ne (Ne.symm hfl), Function.update_self]
      exact hal.1
    rcases mem_f_ctrl.mp ha with ⟨af, haf, rfl⟩ | ⟨hResponse, af, haf, rfl⟩ | ⟨hStop, rfl⟩
    · exact staysSafe_of_margin hb hbB hSafe
        (margin_brake hb hbB (hLead af) (by rw [Function.update_self]; exact haf.2) hSafe)
    · exact staysSafe_of_margin hb hbB hSafe
        (margin_response hA hb hbB (hLead af) (by rw [Function.update_self]; exact haf.2)
          hResponse)
    · exact staysSafe_of_margin hb hbB hSafe
        (margin_stopped hb hbB (hLead 0) (Function.update_self _ _ _) hStop hSafe)

/-! ### Divergence -/

/-- A stopped follower stays stopped for a full period while the leader keeps its speed. -/
theorem stay_step (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) {f l : Car}
    (hfl : f ≠ l) (u x v : Car → ℝ) (t : ℝ) (hvf : v f = 0) (hvl : 0 ≤ v l) :
    ∃ y ∈ SetM.run ((llc A b B ε hA hb hbB f l).step ⟨(), u, (x, v), t⟩), t + ε ≤ y.time := by
  let a : Acc := Function.update (Function.update u l 0) f 0
  have haf : a f = 0 := Function.update_self _ _ _
  have hal : a l = 0 := by
    simp only [a, Function.update_of_ne (Ne.symm hfl), Function.update_self]
  have ha : a ∈ SetM.run ((llc A b B ε hA hb hbB f l).controller () u (x, v) t) :=
    mem_controller.mpr ⟨0, ⟨by linarith [hb.trans_le hbB], hA⟩,
      mem_f_ctrl.mpr (Or.inr (Or.inr ⟨hvf, rfl⟩))⟩
  have hEvol := constantAcceleration_evolution ({f, l} : Set Car) a x v
    ((llcPlant f l).domain ()) ε fun s _ => by
      change 0 ≤ v f + a f * s ∧ 0 ≤ v l + a l * s
      rw [haf, hal, hvf, zero_mul, add_zero, add_zero]
      exact ⟨le_rfl, hvl⟩
  exact ⟨_, (llc A b B ε hA hb hbB f l).mem_step_of_evolution ⟨(), u, (x, v), t⟩
    (Set.mem_singleton _) ha ε.2.le le_rfl hEvol, le_rfl⟩

/-- A moving follower brakes with `B` until it stops or the period ends, while the leader keeps
its speed. -/
theorem brake_step (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) {f l : Car}
    (hfl : f ≠ l) (u x v : Car → ℝ) (t : ℝ) (hvf : 0 < v f) (hvl : 0 ≤ v l) :
    let a : Acc := Function.update (Function.update u l 0) f (-B)
    let d := min (ε : ℝ) (v f / B)
    ⟨(), a, ((fun i => x i + v i * d + a i * d ^ 2 / 2), (fun i => v i + a i * d)), t + d⟩ ∈
      SetM.run ((llc A b B ε hA hb hbB f l).step ⟨(), u, (x, v), t⟩) := by
  intro a d
  have hB : 0 < B := hb.trans_le hbB
  have haf : a f = -B := Function.update_self _ _ _
  have hal : a l = 0 := by
    simp only [a, Function.update_of_ne (Ne.symm hfl), Function.update_self]
  have ha : a ∈ SetM.run ((llc A b B ε hA hb hbB f l).controller () u (x, v) t) :=
    mem_controller.mpr ⟨0, ⟨by linarith, hA⟩,
      mem_f_ctrl.mpr (Or.inl ⟨-B, ⟨le_rfl, by linarith⟩, rfl⟩)⟩
  have hEvol := constantAcceleration_evolution ({f, l} : Set Car) a x v
    ((llcPlant f l).domain ()) d fun s hs => by
      have hs' : s ≤ v f / B := hs.2.trans (min_le_right _ _)
      have hBs : B * s ≤ v f := by
        rw [le_div_iff₀ hB] at hs'
        linarith
      change 0 ≤ v f + a f * s ∧ 0 ≤ v l + a l * s
      rw [haf, hal, zero_mul, add_zero]
      exact ⟨by linarith, hvl⟩
  exact (llc A b B ε hA hb hbB f l).mem_step_of_evolution ⟨(), u, (x, v), t⟩
    (Set.mem_singleton _) ha (le_min ε.2.le (div_pos hvf hB).le) (min_le_left _ _) hEvol

/-- Runs reach every time: within two cycles a full period passes. -/
theorem llc_diverges (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {f l : Car} (hfl : f ≠ l) :
    ∀ x, (llcPlant f l).domain x.context x.state → (llc A b B ε hA hb hbB f l).Diverges x := by
  let m := llc A b B ε hA hb hbB f l
  have hB : 0 < B := hb.trans_le hbB
  apply SimpleTimeTriggeredModel.diverges_of_uniform _ ε.2
  rintro ⟨⟨⟩, u, ⟨x, v⟩, t⟩ ⟨hvf, hvl⟩
  have hOne : ∀ y ∈ SetM.run (m.step ⟨(), u, (x, v), t⟩),
      y ∈ SetM.run (m.program ⟨(), u, (x, v), t⟩) :=
    fun y hy => m.mem_program_step (m.mem_program_self _) hy
  by_cases hstop : v f = 0
  · obtain ⟨y, hy, hTime⟩ := stay_step A b B ε hA hb hbB hfl u x v t hstop hvl
    exact ⟨y, hOne y hy, hTime⟩
  have hvf' : 0 < v f := lt_of_le_of_ne hvf (Ne.symm hstop)
  let a : Acc := Function.update (Function.update u l 0) f (-B)
  let d := min (ε : ℝ) (v f / B)
  let x' : Car → ℝ := fun i => x i + v i * d + a i * d ^ 2 / 2
  let v' : Car → ℝ := fun i => v i + a i * d
  have hBrake : (⟨(), a, (x', v'), t + d⟩ : Config Unit Acc OdeSt) ∈
      SetM.run (m.step ⟨(), u, (x, v), t⟩) :=
    brake_step A b B ε hA hb hbB hfl u x v t hvf' hvl
  by_cases hLong : (ε : ℝ) ≤ v f / B
  · refine ⟨_, hOne _ hBrake, ?_⟩
    simp only [d, min_eq_left hLong, le_refl]
  -- The follower stops before the period ends; then it stays stopped for a full period.
  have hd : d = v f / B := min_eq_right (le_of_not_ge hLong)
  have hv'f : v' f = 0 := by
    simp only [v', a, Function.update_self, hd]
    field_simp
    ring
  have hv'l : 0 ≤ v' l := (m.step_domain _ _ hBrake).2
  obtain ⟨z, hz, hTime⟩ := stay_step A b B ε hA hb hbB hfl a x' v' (t + d) hv'f hv'l
  refine ⟨z, m.mem_program_step (hOne _ hBrake) hz, ?_⟩
  have : 0 ≤ d := by rw [hd]; exact (div_pos hvf' hB).le
  linarith

/-! ### The model is FM11's program

Both programs are loops of one cycle. FM11's controllers decide the accelerations of the two cars
independently of the previous command, and FM11's flow keeps them constant (`a' = 0`), which is
the model's fixed command; the other cars are unconstrained in both. So the cycles correspond,
and so do the runs. -/

/-- One cycle of FM11's loop, on its triple of positions, velocities and accelerations. -/
def fm11Step (A b B ε : ℝ) (f l : Car) (r : xva) : SetM xva := do
  let a ← l_ctrl A B l r.2.2
  let a ← f_ctrl A b B ε f l r.1 r.2.1 a
  dyn ε {f, l} r.1 r.2.1 a

theorem fm11_llc_eq (A b B ε : ℝ) (f l : Car) (x v a : Car → ℝ) :
    FM11.llc A b B ε f l x v a = (do
      let n ← choose ℕ
      let r ← repeatStep (fm11Step A b B ε f l) n (x, v, a)
      return ({ x := r.1, v := r.2.1 } : LaneResult)) := by
  unfold FM11.llc
  simp only [← forIn_range_repeat]
  congr 1
  funext n
  congr 1
  congr 1
  funext _ r
  simp only [fm11Step, bind_assoc]

theorem llc_program_eq (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (f l : Car) (x : Config Unit Acc OdeSt) :
    (llc A b B ε hA hb hbB f l).program x = (do
      let n ← choose ℕ
      repeatStep (llc A b B ε hA hb hbB f l).step n x) := by
  rw [HybridModel.program_eq]
  unfold HybridModel.iterate
  simp only [bind_pure, forIn_range_repeat]


/-- FM11's follower controller decides the follower's acceleration independently of the
previous command. -/
theorem f_ctrl_rebase {A b B ε : ℝ} {f l : Car} {x v a a' : Car → ℝ}
    (h : a' ∈ SetM.run (f_ctrl A b B ε f l x v a)) :
    ∃ af, a' = Function.update a f af ∧
      ∀ a₀, Function.update a₀ f af ∈ SetM.run (f_ctrl A b B ε f l x v a₀) := by
  rcases mem_f_ctrl.mp h with ⟨af, haf, rfl⟩ | ⟨hs, af, haf, rfl⟩ | ⟨hs, rfl⟩
  · exact ⟨af, rfl, fun _ => mem_f_ctrl.mpr (Or.inl ⟨af, haf, rfl⟩)⟩
  · exact ⟨af, rfl, fun _ => mem_f_ctrl.mpr (Or.inr (Or.inl ⟨hs, af, haf, rfl⟩))⟩
  · exact ⟨0, rfl, fun _ => mem_f_ctrl.mpr (Or.inr (Or.inr ⟨hs, rfl⟩))⟩

/-- After both controllers, the accelerations of the two cars do not depend on the previous
command. -/
theorem update_agree {f l : Car} (p q : Car → ℝ) (al af : ℝ) :
    ∀ i ∈ ({f, l} : Set Car), Function.update (Function.update p l al) f af i =
      Function.update (Function.update q l al) f af i := by
  intro i hi
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl <;> simp [Function.update_apply]

/-- A function with zero derivative on `[0, d]` is constant there. -/
theorem const_of_deriv_zero {g : ℝ → ℝ} {d : ℝ}
    (h : ∀ τ ∈ Set.Icc 0 d, HasDerivWithinAt g 0 (Set.Icc 0 d) τ) :
    ∀ τ ∈ Set.Icc 0 d, g τ = g 0 := fun τ hτ =>
  constant_of_zero_derivative g τ hτ.1 fun s hs =>
    (h s ⟨hs.1, hs.2.trans hτ.2⟩).mono (Set.Icc_subset_Icc le_rfl hτ.2)

/-- An evolution of FM11's `dyn` is one of the model's flow, under any command that agrees with
FM11's accelerations on the two cars. -/
theorem evolution_of_fm11 {ε : PosReal} {f l : Car} {x v a : Car → ℝ} {c : Acc}
    (hc : ∀ i ∈ ({f, l} : Set Car), a i = c i) {traj : ℝ → xva × ℝ} {d : ℝ}
    (h : IsEvolution traj (Evolvable.denotation (motion {f, l}, time)) (domain ε {f, l})
      ((x, v, a), 0) d) :
    IsEvolution (fun τ => (((traj τ).1.1, (traj τ).1.2.1), (traj τ).2))
      (Evolvable.denotation ((llcPlant f l).dynamics () c, timeODE))
      (fun (s, τ) => τ ≤ (ε : ℝ) ∧ (llcPlant f l).domain () s) ((x, v), 0) d := by
  obtain ⟨hInit, hDom, hOde, hTime⟩ := h
  have hcars : ((({f, l} : Finset Car)) : Set Car) = {f, l} := Finset.coe_pair
  have hmem : ∀ i ∈ ({f, l} : Set Car), i ∈ (motion {f, l}, time).1.1 := fun i hi => by
    change i ∈ ((({f, l} : Finset Car)) : Set Car)
    rw [hcars]
    exact hi
  refine ⟨by simp only [hInit], fun τ hτ => ?_, fun τ hτ => ?_, hTime⟩
  · obtain ⟨hv, hle⟩ := hDom τ hτ
    exact ⟨hle, hv f (by simp), hv l (by simp)⟩
  · obtain ⟨hx, hv, ha⟩ := hOde τ hτ
    refine ⟨fun i hi => hx i (hmem i hi), fun i hi => ?_⟩
    have hConst := const_of_deriv_zero (g := fun τ => (traj τ).1.2.2 i)
      (fun s hs => (hOde s hs).2.2 i (hmem i hi)) τ hτ
    have h0 : (traj 0).1.2.2 i = a i := by rw [hInit]
    have := hv i (hmem i hi)
    simp only [motion, llcPlant] at hConst this ⊢
    rw [hConst, h0, hc i hi] at this
    exact this

/-- A flow of the model is an evolution of FM11's `dyn` with the accelerations kept constant. -/
theorem evolution_to_fm11 {ε : PosReal} {f l : Car} {x v a : Car → ℝ} {c : Acc}
    (hc : ∀ i ∈ ({f, l} : Set Car), a i = c i) {traj : ℝ → OdeSt × ℝ} {d : ℝ}
    (h : IsEvolution traj (Evolvable.denotation ((llcPlant f l).dynamics () c, timeODE))
      (fun (s, τ) => τ ≤ (ε : ℝ) ∧ (llcPlant f l).domain () s) ((x, v), 0) d) :
    IsEvolution (fun τ => (((traj τ).1.1, (traj τ).1.2, a), (traj τ).2))
      (Evolvable.denotation (motion {f, l}, time)) (domain ε {f, l}) ((x, v, a), 0) d := by
  obtain ⟨hInit, hDom, hOde, hTime⟩ := h
  have hcars : ((({f, l} : Finset Car)) : Set Car) = {f, l} := Finset.coe_pair
  have hmem : ∀ i, i ∈ (motion {f, l}, time).1.1 → i ∈ ({f, l} : Set Car) := fun i hi => by
    have hi' : i ∈ ((({f, l} : Finset Car)) : Set Car) := hi
    rwa [hcars] at hi'
  refine ⟨by simp only [hInit], fun τ hτ => ?_, fun τ hτ => ?_, hTime⟩
  · obtain ⟨hle, hvf, hvl⟩ := hDom τ hτ
    refine ⟨fun i hi => ?_, hle⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hvf
    · exact hvl
  · obtain ⟨hx, hv⟩ := hOde τ hτ
    refine ⟨fun i hi => hx i (hmem i hi), fun i hi => ?_, fun i _ => hasDerivWithinAt_const _ _ _⟩
    have hi := hmem i hi
    have := hv i hi
    simp only [motion, llcPlant] at this ⊢
    rw [hc i hi]
    exact this


/-- A cycle of FM11's loop is a cycle of the model with the same positions and velocities. -/
theorem step_of_fm11 {A b B : ℝ} {ε : PosReal} {hA : 0 ≤ A} {hb : 0 < b} {hbB : b ≤ B}
    {f l : Car} {r r' : xva} {y : Config Unit Acc OdeSt}
    (hR : r.1 = y.state.1 ∧ r.2.1 = y.state.2) (h : r' ∈ SetM.run (fm11Step A b B ε f l r)) :
    ∃ y' ∈ SetM.run ((llc A b B ε hA hb hbB f l).step y),
      r'.1 = y'.state.1 ∧ r'.2.1 = y'.state.2 := by
  obtain ⟨⟨⟩, u, ⟨xs, vs⟩, t⟩ := y
  obtain ⟨x, v, a⟩ := r
  obtain ⟨rfl, rfl⟩ := hR
  simp only [fm11Step, dyn, mem_run_bind] at h
  obtain ⟨a1, ha1, a2, ha2, ⟨⟨xe, ve, ae⟩, te⟩, hp, hr'⟩ := h
  obtain ⟨al, hal, rfl⟩ := mem_l_ctrl.mp ha1
  obtain ⟨af, rfl, hRebase⟩ := f_ctrl_rebase ha2
  obtain ⟨d, hd, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp hp
  have hFlow := evolution_of_fm11 (ε := ε) (update_agree a u al af) hEvol
  obtain rfl : r' = (xe, ve, ae) := hr'
  refine ⟨⟨(), Function.update (Function.update u l al) f af, (xe, ve), t + te⟩, ?_, rfl, rfl⟩
  simp only [HybridModel.step, mem_run_bind, mem_run_pure, Prod.exists]
  refine ⟨(), rfl, _, mem_controller.mpr ⟨al, hal, hRebase _⟩, xe, ve, te, ?_, rfl⟩
  rw [SimpleTimeTriggeredModel.flow_def]
  exact (mem_evolve_iff _ _ _ _).mpr ⟨d, hd, _, hFlow, by simp only [hEnd]⟩

/-- A cycle of the model is a cycle of FM11's loop with the same positions and velocities. -/
theorem fm11_of_step {A b B : ℝ} {ε : PosReal} {hA : 0 ≤ A} {hb : 0 < b} {hbB : b ≤ B}
    {f l : Car} {r : xva} {y y' : Config Unit Acc OdeSt}
    (hR : r.1 = y.state.1 ∧ r.2.1 = y.state.2)
    (h : y' ∈ SetM.run ((llc A b B ε hA hb hbB f l).step y)) :
    ∃ r' ∈ SetM.run (fm11Step A b B ε f l r), r'.1 = y'.state.1 ∧ r'.2.1 = y'.state.2 := by
  obtain ⟨⟨⟩, u, ⟨xs, vs⟩, t⟩ := y
  obtain ⟨x, v, a⟩ := r
  obtain ⟨rfl, rfl⟩ := hR
  simp only [HybridModel.step, SimpleTimeTriggeredModel.flow_def, mem_run_bind, mem_run_pure,
    Prod.exists] at h
  obtain ⟨⟨⟩, -, c, hc, xe, ve, de, hs, rfl⟩ := h
  obtain ⟨al, hal, hc'⟩ := mem_controller.mp hc
  obtain ⟨af, rfl, hRebase⟩ := f_ctrl_rebase hc'
  obtain ⟨d, hd, traj, hEvol, hEnd⟩ := (mem_evolve_iff _ _ _ _).mp hs
  have hFm := evolution_to_fm11 (ε := ε) (update_agree a u al af) hEvol
  refine ⟨((traj d).1.1, (traj d).1.2, Function.update (Function.update a l al) f af), ?_, ?_⟩
  · simp only [fm11Step, dyn, mem_run_bind]
    exact ⟨_, mem_l_ctrl.mpr ⟨al, hal, rfl⟩, _, hRebase _, _,
      (mem_evolve_iff _ _ _ _).mpr ⟨d, hd, _, hFm, rfl⟩, rfl⟩
  · simp [hEnd]

/-- Any number of cycles of FM11's loop are as many cycles of the model. -/
theorem repeat_of_fm11 {A b B : ℝ} {ε : PosReal} {hA : 0 ≤ A} {hb : 0 < b} {hbB : b ≤ B}
    {f l : Car} : ∀ (n : ℕ) (r : xva) (y : Config Unit Acc OdeSt),
      r.1 = y.state.1 ∧ r.2.1 = y.state.2 →
      ∀ r' ∈ SetM.run (repeatStep (fm11Step A b B ε f l) n r),
        ∃ y' ∈ SetM.run (repeatStep (llc A b B ε hA hb hbB f l).step n y),
          r'.1 = y'.state.1 ∧ r'.2.1 = y'.state.2
  | 0, r, y, hR, r', h => ⟨y, Set.mem_singleton y, by rw [Set.mem_singleton_iff.mp h]; exact hR⟩
  | n + 1, r, y, hR, r', h => by
    simp only [repeatStep, mem_run_bind] at h
    obtain ⟨r₁, h₁, h₂⟩ := h
    obtain ⟨y₁, hy₁, hR₁⟩ := step_of_fm11 hR h₁
    obtain ⟨y', hy', hR'⟩ := repeat_of_fm11 n r₁ y₁ hR₁ r' h₂
    exact ⟨y', by simp only [repeatStep, mem_run_bind]; exact ⟨y₁, hy₁, hy'⟩, hR'⟩

/-- Any number of cycles of the model are as many cycles of FM11's loop. -/
theorem fm11_of_repeat {A b B : ℝ} {ε : PosReal} {hA : 0 ≤ A} {hb : 0 < b} {hbB : b ≤ B}
    {f l : Car} : ∀ (n : ℕ) (r : xva) (y : Config Unit Acc OdeSt),
      r.1 = y.state.1 ∧ r.2.1 = y.state.2 →
      ∀ y' ∈ SetM.run (repeatStep (llc A b B ε hA hb hbB f l).step n y),
        ∃ r' ∈ SetM.run (repeatStep (fm11Step A b B ε f l) n r),
          r'.1 = y'.state.1 ∧ r'.2.1 = y'.state.2
  | 0, r, y, hR, y', h => ⟨r, Set.mem_singleton r, by rw [Set.mem_singleton_iff.mp h]; exact hR⟩
  | n + 1, r, y, hR, y', h => by
    simp only [repeatStep, mem_run_bind] at h
    obtain ⟨y₁, h₁, h₂⟩ := h
    obtain ⟨r₁, hr₁, hR₁⟩ := fm11_of_step hR h₁
    obtain ⟨r', hr', hR'⟩ := fm11_of_repeat n r₁ y₁ hR₁ y' h₂
    exact ⟨r', by simp only [repeatStep, mem_run_bind]; exact ⟨r₁, hr₁, hr'⟩, hR'⟩

/-- The model's runs give exactly FM11's outputs: `(x', v')` is an output of `FM11.llc` started
from positions `x`, velocities `v` and accelerations `a` iff some run of the model started there
ends with positions `x'` and velocities `v'`. -/
theorem llc_outputs_eq_fm11 (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (f l : Car) (x v a : Car → ℝ) (t : ℝ) (x' v' : Car → ℝ) :
    { x := x', v := v' } ∈ SetM.run (FM11.llc A b B ε f l x v a) ↔
      ∃ y ∈ SetM.run ((llc A b B ε hA hb hbB f l).program ⟨(), a, (x, v), t⟩),
        y.state = (x', v') := by
  rw [fm11_llc_eq, llc_program_eq]
  simp only [mem_run_bind, mem_run_choose, true_and, mem_run_pure, LaneResult.mk.injEq]
  constructor
  · rintro ⟨n, r', hr', rfl, rfl⟩
    obtain ⟨y', hy', h₁, h₂⟩ := repeat_of_fm11 n (x, v, a) ⟨(), a, (x, v), t⟩ ⟨rfl, rfl⟩ r' hr'
    exact ⟨y', ⟨n, hy'⟩, Prod.ext h₁.symm h₂.symm⟩
  · rintro ⟨y', ⟨n, hy'⟩, hState⟩
    obtain ⟨r', hr', h₁, h₂⟩ := fm11_of_repeat n (x, v, a) ⟨(), a, (x, v), t⟩ ⟨rfl, rfl⟩ y' hy'
    exact ⟨n, r', hr', by rw [h₁, hState], by rw [h₂, hState]⟩

/-! ### The claim

`llc_verified` is assembled field by field from one theorem per claim. -/

/-- For two distinct cars, safe following is the invariant `Safe` together with the plant's
domain. -/
theorem following_iff {b B : ℝ} {f l : Car} (hfl : f ≠ l) (y : Config Unit Acc OdeSt) :
    Following b B f l y ↔ Safe b B f l y.state ∧ (llcPlant f l).domain () y.state := by
  obtain ⟨_, _, ⟨x, v⟩, _⟩ := y
  constructor
  · intro h
    obtain ⟨hLt, hStop, hvf, hvl⟩ := h.2 hfl
    exact ⟨⟨hLt, hStop⟩, hvf, hvl⟩
  · rintro ⟨⟨hLt, hStop⟩, hvf, hvl⟩
    exact ⟨hLt.le, fun _ => ⟨hLt, hStop, hvf, hvl⟩⟩

/-- Safe: every run from safe following keeps safe following. -/
theorem llc_safe (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) (f l : Car) :
    ∀ x, Following b B f l x →
      ∀ y ∈ SetM.run ((llc A b B ε hA hb hbB f l).program x), Following b B f l y := by
  by_cases hfl : f = l
  · subst hfl
    rintro _ _ ⟨_, _, ⟨x, v⟩, _⟩ _
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  intro x hx y hy
  exact (following_iff hfl y).mpr
    (((llc_safety A b B ε hA hb hbB f l).and_domain fun ⟨⟩ _ h ⟨⟩ _ => h).ensures x
      ((following_iff hfl x).mp hx) y hy)

/-- Ready: on every run from safe following, every decision can be carried out. -/
theorem llc_ready (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {f l : Car} (hfl : f ≠ l) :
    ∀ x, Following b B f l x →
      ∀ y ∈ SetM.run ((llc A b B ε hA hb hbB f l).program x), (llc A b B ε hA hb hbB f l).Ready y :=
  fun x hx y hy _ _ _ _ => ((llc A b B ε hA hb hbB f l).flow_nonempty_iff _ _ _).mpr
    ((following_iff hfl y).mp (llc_safe A b B ε hA hb hbB f l x hx y hy)).2

/-- Continues: on every run from safe following, whatever is decided, the run can go on past
every time. Every decision can be carried out (`llc_ready`), its flow ends in the plant's domain,
and from there time diverges (`llc_diverges`). -/
theorem llc_continues (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {f l : Car} (hfl : f ≠ l) :
    ∀ x, Following b B f l x →
      ∀ y ∈ SetM.run ((llc A b B ε hA hb hbB f l).program x),
        (llc A b B ε hA hb hbB f l).Continues y :=
  fun x hx y hy => (llc A b B ε hA hb hbB f l).continues_of_ready
    (llc_ready A b B ε hA hb hbB hfl x hx y hy)
    fun z hz => llc_diverges A b B ε hA hb hbB hfl z
      ((llc A b B ε hA hb hbB f l).step_domain y z hz)

/-- Safe following is satisfiable: a stopped follower one unit behind a stopped leader. -/
theorem following_satisfiable {b B : ℝ} {f l : Car} (hfl : f ≠ l) :
    ∃ x, Following b B f l x := by
  let x : Car → ℝ := fun i => if i = l then 1 else 0
  have hxf : x f = 0 := by simp [x, hfl]
  have hxl : x l = 1 := by simp [x]
  refine ⟨⟨(), fun _ => 0, (x, fun _ => 0), 0⟩, ?_⟩
  change f.IsBehind l b B x fun _ => 0
  refine ⟨by rw [hxf, hxl]; norm_num, fun _ => ⟨by rw [hxf, hxl]; norm_num, ?_, le_rfl, le_rfl⟩⟩
  rw [hxf, hxl]
  norm_num

/-- Safe following can fail: the follower ahead of the leader. -/
theorem following_falsifiable {b B : ℝ} {f l : Car} (hfl : f ≠ l) :
    ∃ x, ¬ Following b B f l x := by
  let x : Car → ℝ := fun i => if i = f then 1 else 0
  have hxf : x f = 1 := by simp [x]
  have hxl : x l = 0 := by simp [x, Ne.symm hfl]
  refine ⟨⟨(), fun _ => 0, (x, fun _ => 0), 0⟩, fun h => ?_⟩
  have h' : x f ≤ x l := h.1
  rw [hxf, hxl] at h'
  norm_num at h'

/-- FM11's local lane control, verified with safe following as precondition and postcondition:
- `safe`: every run from safe following keeps it (`llc_safe`);
- `continues`: whatever is decided on such a run, it can go on past every time
  (`llc_continues`);
- `nontrivial`: safe following can hold (`following_satisfiable`) and can fail
  (`following_falsifiable`). -/
theorem llc_verified (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {f l : Car} (hfl : f ≠ l) :
    (llc A b B ε hA hb hbB f l).Verified (Following b B f l) (Following b B f l) where
  safe := llc_safe A b B ε hA hb hbB f l
  continues := llc_continues A b B ε hA hb hbB hfl
  nontrivial :=
    let ⟨x, hx⟩ := following_satisfiable (b := b) (B := B) hfl
    let ⟨y, hy⟩ := following_falsifiable (b := b) (B := B) hfl
    ⟨x, y, hx, hy⟩

end Proofs

end CPSLib.LlcFM11
