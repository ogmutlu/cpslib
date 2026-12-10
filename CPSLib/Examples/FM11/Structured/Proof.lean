import CPSLib.Examples.FM11.Structured.Model
import CPSLib.Examples.FM11.Lemmas
import CPSLib.Stdlib.ModelFacts
import CPSLib.Tactic.OdeDeriv

/-!
# Highway Car Control Case Study (FM11): proofs of the verified claims of the hybrid models

This file imports the hybrid models and the shared lemmas (`CPSLib.Examples.FM11.Lemmas`), not
`Challenge.lean`, and proves the four verified claims, each assembled field by field:
- `llc_verified`: safe following as precondition and postcondition, from `llc_safe`
  (`SimpleTimeTriggeredModel.Safety`), `llc_timeLockFree`, `following_satisfiable` and
  `following_falsifiable`.
- `glc_verified`, `lhc_verified` and `ghc_verified`: safe lanes as precondition; as postcondition
  safe lanes whose cars are safely behind all their successive leaders (`laneSafe_star`).
  The three models share the plant `carsPlant` and the controller of a car `ctrlCar`, so they
  share the proofs: a period of motion keeps a lane safe (`flow_keeps_laneSafe`), and braking
  every moving car gains a period (`brakeAll_gain`).

The flow facts are proved here, on the plants of the models: one follower and its leader
(`follower_staysSafe`) for every plant that moves the two cars forward with FM11's motion
(`MovesForward`). Both `llcPlant` and `carsPlant` do.

What a controller may command is proved in two halves. Every command it may give is one that
FM11's proofs allow: a triple, proved by `vcgen` on the controller as the model writes it, with the
loop invariants given in the proof (`laneController_spec`, `ghcController_spec`). And braking is
one of its commands: a membership, proved by `setm_mem` (`brake_mem_laneController`).
-/

noncomputable section

open CPSLib Std.WP
set_option experimental.vcgen true

namespace FM11.Structured

/-! ## Specifications -/

/-- Safe following, FM11's `Car.IsBehind`: the follower `f` is behind the leader `l` and stops
before the leader can, braking with `b` and `B`. -/
def Following (b B : ℝ) (f l : Car) : OdeSt → Prop
  | (x, v) => f.IsBehind l b B x v

/-- A safe lane (`FM11.LaneSafe`): nonnegative velocities, distinct positions, and each car safely
behind its leader. -/
def SafeLane (b B : ℝ) (cars : Finset Car) : OdeSt → Prop
  | (x, v) => LaneSafe cars b B x v

/-- The postcondition of FM11's lane theorems: the lane is safe, and every car is safely behind
all its successive leaders, FM11's `i << L*(i)` (`Car.IsBehindLStar`). -/
def SafeLaneStar (b B : ℝ) (cars : Finset Car) : OdeSt → Prop
  | (x, v) => LaneSafe cars b B x v ∧ ∀ i ∈ cars, i.IsBehindLStar cars b B x v

/-- Every lane of the highway is safe. -/
def SafeHighway (b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car) : OdeSt → Prop
  | state => ∀ l ∈ lanes, SafeLane b B (cars l) state

/-- The postcondition of FM11's highway theorem: every lane is safe, and in every lane each car
is safely behind all its successive leaders. -/
def SafeHighwayStar (b B : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car) : OdeSt → Prop
  | state => ∀ l ∈ lanes, SafeLaneStar b B (cars l) state

/-! ## A follower behind its leader

The flow facts of FM11's Appendix A.1, for every plant that moves a follower `f` and its leader `l`
with FM11's motion, `x' = v`, `v' = a`, inside a domain that keeps both driving forward. -/

/-- The plant `p` moves the cars `f` and `l` in context `k` with FM11's motion, and its domain keeps
both driving forward. -/
structure MovesForward {K : Type} (p : Plant OdeSt Accel K Qode) (k : K) (f l : Car) : Prop where
  motion : ∃ S : Set Car, f ∈ S ∧ l ∈ S ∧
    ∀ a, p.dynamics k a = (S, fun s : OdeSt => (s.2, a))
  forward : ∀ s, p.domain k s → 0 ≤ s.2 f ∧ 0 ≤ s.2 l

/-- Strict safe following, the invariant: FM11's `IsBehind` for distinct cars, without the
velocities, which the plant's domain keeps. -/
def Safe (b B : ℝ) (f l : Car) : OdeSt → Prop
  | (x, v) => x f < x l ∧ x f + v f ^ 2 / (2 * b) < x l + v l ^ 2 / (2 * B)

/-- How far the leader's stopping point is ahead of the follower's. -/
def stopMargin (b B : ℝ) (f l : Car) : OdeSt → ℝ :=
  fun (x, v) => (x l + v l ^ 2 / (2 * B)) - (x f + v f ^ 2 / (2 * b))

section Follower

variable {K : Type} {p : Plant OdeSt Accel K Qode} {k : K} {f l : Car}

/-- While the stopping margin stays positive, the follower cannot reach the leader. -/
theorem staysSafe_of_margin (hp : MovesForward p k f l) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    {ε : PosReal} {x v : Car → ℝ} {a : Accel} (hSafe : Safe b B f l (x, v))
    (hMargin : p.StaysIn (fun s => 0 < stopMargin b B f l s) ε k a (x, v)) :
    p.StaysIn (Safe b B f l) ε k a (x, v) := by
  obtain ⟨S, hf, hl, hDyn⟩ := hp.motion
  unfold Plant.StaysIn at hMargin ⊢
  rw [hDyn] at hMargin ⊢
  let ode := ((S, fun s : OdeSt => (s.2, a)), timeODE)
  let domain : OdeSt × ℝ → Prop := fun (s, t) => t ≤ (ε : ℝ) ∧ p.domain k s
  let pre : OdeSt × ℝ → Prop := fun (s, t) => s = (x, v) ∧ t = 0
  apply dC (post := fun (s, _) => Safe b B f l s) hMargin
  let cutDomain (s : OdeSt × ℝ) := domain s ∧ 0 < stopMargin b B f l s.1
  let gap : OdeSt × ℝ → ℝ := fun ((x', _), _) => x' f - x' l
  let gap' : OdeSt × ℝ → ℝ := fun ((_, v'), _) => v' f - v' l
  have hOrder : Ensures (evolve ode cutDomain) pre (fun s => gap s < 0) := by
    apply noCrossing gap gap'
    · ode_deriv [ode, timeODE, gap, gap']
    · rintro ⟨s, t⟩ ⟨rfl, rfl⟩
      exact sub_neg.mpr hSafe.1
    · rintro ⟨⟨xt, vt⟩, _⟩ ⟨⟨_, hDom⟩, hPos⟩ hGap
      obtain ⟨hvf, hvl⟩ := hp.forward _ hDom
      dsimp [stopMargin, gap, gap'] at hPos hGap hvf hvl ⊢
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
theorem margin_brake (hp : MovesForward p k f l) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    {ε : PosReal} {x v : Car → ℝ} {a : Accel} (hLead : -B ≤ a l) (hBrake : a f ≤ -b)
    (hSafe : Safe b B f l (x, v)) :
    p.StaysIn (fun s => 0 < stopMargin b B f l s) ε k a (x, v) := by
  obtain ⟨S, hf, hl, hDyn⟩ := hp.motion
  have hB : 0 < B := hb.trans_le hbB
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  apply p.staysIn_pos_of_reserve ε (stopMargin b B f l) (fun _ => 0)
    (fun ((_, v'), _) => v' l * (B + a l) / B + v' f * (-(b + a f)) / b)
  · rw [hDyn]
    ode_deriv [timeODE, stopMargin, divAsMul]
    field_simp
    ring
  · exact sub_pos.mpr hSafe.2
  · intro s _ _ hDom
    obtain ⟨hvf, hvl⟩ := hp.forward s hDom
    exact add_nonneg (div_nonneg (mul_nonneg hvl (by linarith)) hB.le)
      (div_nonneg (mul_nonneg hvf (by linarith)) hb.le)
  · intro _ _ _ _; exact le_rfl

/-- Any admissible acceleration keeps the stopping margin for one period when FM11's
response-time guard `Safe_ε` holds. -/
theorem margin_response (hp : MovesForward p k f l) {A b B : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (hbB : b ≤ B) {ε : PosReal} {x v : Car → ℝ} {a : Accel} (hLead : -B ≤ a l)
    (hFollow : a f ≤ A) (hResponse : Safe_ε A b B ε x v f l) :
    p.StaysIn (fun s => 0 < stopMargin b B f l s) ε k a (x, v) := by
  obtain ⟨S, hf, hl, hDyn⟩ := hp.motion
  have hB : 0 < B := hb.trans_le hbB
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  apply p.staysIn_pos_of_reserve ε (stopMargin b B f l)
    (fun (s, t) => (A / b + 1) * (A / 2 * (ε - t) ^ 2 + (ε - t) * s.2 f))
    (fun ((_, v'), t) => v' l * (B + a l) / B + (A - a f) * (v' f + (A + b) * (ε - t)) / b)
  · rw [hDyn]
    ode_deriv [timeODE, stopMargin, divAsMul]
    field_simp
    ring
  · dsimp [Safe_ε, stopMargin] at hResponse ⊢
    linarith
  · intro s t ht hDom
    obtain ⟨hvf, hvl⟩ := hp.forward s hDom
    exact add_nonneg (div_nonneg (mul_nonneg hvl (by linarith)) hB.le)
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hFollow)
        (add_nonneg hvf (mul_nonneg (by linarith) (sub_nonneg.mpr ht)))) hb.le)
  · intro s t ht hDom
    have hvf := (hp.forward s hDom).1
    have hRem := sub_nonneg.mpr ht
    positivity

/-- A stopped follower that stays stopped keeps the stopping margin. -/
theorem margin_stopped (hp : MovesForward p k f l) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    {ε : PosReal} {x v : Car → ℝ} {a : Accel} (hLead : -B ≤ a l) (hStay : a f = 0)
    (hStop : v f = 0) (hSafe : Safe b B f l (x, v)) :
    p.StaysIn (fun s => 0 < stopMargin b B f l s) ε k a (x, v) := by
  obtain ⟨S, hf, hl, hDyn⟩ := hp.motion
  have hB : 0 < B := hb.trans_le hbB
  unfold Plant.StaysIn
  rw [hDyn]
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  let ode := ((S, fun s : OdeSt => (s.2, a)), timeODE)
  let domain : OdeSt × ℝ → Prop := fun (s, t) => t ≤ (ε : ℝ) ∧ p.domain k s
  let pre : OdeSt × ℝ → Prop := fun (s, t) => s = (x, v) ∧ t = 0
  have hStopped : Ensures (evolve ode domain) pre (fun ((_, v'), _) => v' f = 0) := by
    apply dIeq (σ := OdeSt × ℝ) (fun ((_, v'), _) => v' f) (fun _ => a f)
    · ode_deriv [ode, timeODE]
    · rintro ⟨s, t⟩ ⟨rfl, rfl⟩
      exact hStop
    · intro _ _
      exact hStay
  apply dC (post := fun (s, _) => 0 < stopMargin b B f l s) hStopped
  apply dIgt (σ := OdeSt × ℝ) (fun (s, _) => stopMargin b B f l s)
    (fun ((_, v'), _) => v' l * (B + a l) / B + v' f * (-(b + a f)) / b)
  · ode_deriv [ode, timeODE, stopMargin, divAsMul]
    field_simp
    ring
  · rintro ⟨s, t⟩ ⟨rfl, rfl⟩
    exact sub_pos.mpr hSafe.2
  · rintro ⟨⟨x', v'⟩, _⟩ ⟨⟨_, hDom⟩, hvf0⟩
    have hvl := (hp.forward _ hDom).2
    dsimp only at hvf0 hvl ⊢
    rw [hvf0, zero_mul, zero_div, add_zero]
    exact div_nonneg (mul_nonneg hvl (by linarith)) hB.le

/-- A follower that chose as FM11's follower controller allows (`FollowerChoice`), behind a leader
that brakes with at most `B`, stays safely behind it for a period. -/
theorem follower_staysSafe (hp : MovesForward p k f l) {A b B : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (hbB : b ≤ B) {ε : PosReal} {x v : Car → ℝ} {a : Accel} (hSafe : Safe b B f l (x, v))
    (hLead : -B ≤ a l) (hChoice : FollowerChoice A b B ε f l x v (a f)) :
    p.StaysIn (Safe b B f l) ε k a (x, v) := by
  refine staysSafe_of_margin hp hb hbB hSafe ?_
  rcases hChoice with ⟨-, hBrake⟩ | ⟨hResponse, -, hAcc⟩ | ⟨hStop, hStay⟩
  · exact margin_brake hp hb hbB hLead hBrake hSafe
  · exact margin_response hp hA hb hbB hLead hAcc hResponse
  · exact margin_stopped hp hb hbB hLead hStay hStop hSafe

end Follower

/-! ## Local lane control -/

/-! ### Safety -/

/-- Every command of the model's controller is one that FM11's proofs allow: the leader brakes with
at most `B`, and the follower chooses as `FollowerChoice` allows. -/
theorem llcController_spec (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (f l : Car) (u x v : Car → ℝ) (t : ℝ) :
    ⦃True⦄ (llc A b B ε hA hb hbB f l).controller () u (x, v) t
    ⦃fun a => f ≠ l → -B ≤ a l ∧ FollowerChoice A b B ε f l x v (a f)⦄ := by
  change ⦃True⦄ (do let a ← l_ctrl A B l u; f_ctrl A b B ε f l x v a) ⦃_⦄
  unfold l_ctrl f_ctrl
  dsimp only
  vcgen
  all_goals
    rename_i hfl
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hfl)]
    grind

/-- The plant of local lane control moves both cars forward. -/
theorem llcPlant_movesForward (f l : Car) : MovesForward (llcPlant f l) () f l :=
  ⟨⟨{f, l}, by simp, by simp, fun _ => rfl⟩, fun _ h => h⟩

/-- The safety argument: every decision keeps `Safe` for one period. For a follower that is its
own leader `Safe` cannot hold, so there is nothing to show. -/
theorem llc_safety (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (f l : Car) : (llc A b B ε hA hb hbB f l).Safety (fun _ _ => Safe b B f l) where
  controller := by
    rintro ⟨⟩ u ⟨x, v⟩ t hSafe a ha
    by_cases hfl : f = l
    · subst hfl
      exact absurd hSafe.1 (lt_irrefl _)
    obtain ⟨hLead, hChoice⟩ :=
      (llcController_spec A b B ε hA hb hbB f l u x v t).le_wp trivial a ha hfl
    exact follower_staysSafe (llcPlant_movesForward f l) hA hb hbB hSafe hLead hChoice

/-! ### Divergence -/

/-- A stopped follower stays stopped for a full period while the leader keeps its speed. -/
theorem stay_step (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) {f l : Car}
    (hfl : f ≠ l) (u x v : Car → ℝ) (t : ℝ) (hvf : v f = 0) (hvl : 0 ≤ v l) :
    ∃ y ∈ SetM.run ((llc A b B ε hA hb hbB f l).step ⟨(), u, (x, v), t⟩), t + ε ≤ y.time := by
  let a : Accel := Function.update (Function.update u l 0) f 0
  have haf : a f = 0 := Function.update_self _ _ _
  have hal : a l = 0 := by
    simp only [a, Function.update_of_ne (Ne.symm hfl), Function.update_self]
  have ha : a ∈ SetM.run ((llc A b B ε hA hb hbB f l).controller () u (x, v) t) := by
    have hB : 0 < B := hb.trans_le hbB
    setm_mem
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
    let a : Accel := Function.update (Function.update u l 0) f (-B)
    let d := min (ε : ℝ) (v f / B)
    ⟨(), a, ((fun i => x i + v i * d + a i * d ^ 2 / 2), (fun i => v i + a i * d)), t + d⟩ ∈
      SetM.run ((llc A b B ε hA hb hbB f l).step ⟨(), u, (x, v), t⟩) := by
  intro a d
  have hB : 0 < B := hb.trans_le hbB
  have haf : a f = -B := Function.update_self _ _ _
  have hal : a l = 0 := by
    simp only [a, Function.update_of_ne (Ne.symm hfl), Function.update_self]
  have ha : a ∈ SetM.run ((llc A b B ε hA hb hbB f l).controller () u (x, v) t) := by
    setm_mem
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

/-- From every state of the domain some run gains a full period (`gain_of_rank`, with rank `0`
for a stopped follower and `1` for a moving one): the follower stays stopped, or brakes for a
period or until it stops. -/
theorem llc_gain (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {f l : Car} (hfl : f ≠ l) :
    ∀ x : Config Unit Accel OdeSt, (llcPlant f l).domain x.context x.state →
      ∃ y ∈ SetM.run ((llc A b B ε hA hb hbB f l).program x), x.time + ε ≤ y.time := by
  have hB : 0 < B := hb.trans_le hbB
  refine (llc A b B ε hA hb hbB f l).gain_of_rank
    (fun ⟨_, _, (_, v), _⟩ => if v f = 0 then 0 else 1) ?_
  rintro ⟨⟨⟩, u, ⟨x, v⟩, t⟩ ⟨hvf, hvl⟩
  by_cases hstop : v f = 0
  · obtain ⟨y, hy, hTime⟩ := stay_step A b B ε hA hb hbB hfl u x v t hstop hvl
    exact ⟨y, hy, Or.inl hTime⟩
  have hvf' : 0 < v f := lt_of_le_of_ne hvf (Ne.symm hstop)
  let a : Accel := Function.update (Function.update u l 0) f (-B)
  let d := min (ε : ℝ) (v f / B)
  let x' : Car → ℝ := fun i => x i + v i * d + a i * d ^ 2 / 2
  let v' : Car → ℝ := fun i => v i + a i * d
  have hBrake : (⟨(), a, (x', v'), t + d⟩ : Config Unit Accel OdeSt) ∈
      SetM.run ((llc A b B ε hA hb hbB f l).step ⟨(), u, (x, v), t⟩) :=
    brake_step A b B ε hA hb hbB hfl u x v t hvf' hvl
  refine ⟨_, hBrake, ?_⟩
  by_cases hLong : (ε : ℝ) ≤ v f / B
  · left
    simp only [d, min_eq_left hLong, le_refl]
  -- The follower stops before the period ends.
  have hd : d = v f / B := min_eq_right (le_of_not_ge hLong)
  have hv'f : v' f = 0 := by
    simp only [v', a, Function.update_self, hd]
    field_simp
    ring
  right
  simp [hv'f, hstop]

/-! ### The claim

`llc_verified` is assembled field by field from one theorem per claim. -/

/-- For two distinct cars, safe following is the invariant `Safe` together with the plant's
domain. -/
theorem following_iff {b B : ℝ} {f l : Car} (hfl : f ≠ l) (state : OdeSt) :
    Following b B f l state ↔ Safe b B f l state ∧ (llcPlant f l).domain () state := by
  obtain ⟨x, v⟩ := state
  constructor
  · intro h
    obtain ⟨hLt, hStop, hvf, hvl⟩ := h.2 hfl
    exact ⟨⟨hLt, hStop⟩, hvf, hvl⟩
  · rintro ⟨⟨hLt, hStop⟩, hvf, hvl⟩
    exact ⟨hLt.le, fun _ => ⟨hLt, hStop, hvf, hvl⟩⟩

/-- Safe: every run from safe following keeps safe following. -/
theorem llc_safe (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) (f l : Car) :
    ∀ x, Following b B f l x.state →
      ∀ y ∈ SetM.run ((llc A b B ε hA hb hbB f l).program x), Following b B f l y.state := by
  by_cases hfl : f = l
  · subst hfl
    rintro _ _ ⟨_, _, ⟨x, v⟩, _⟩ _
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  intro x hx y hy
  exact (following_iff hfl y.state).mpr
    (((llc_safety A b B ε hA hb hbB f l).and_domain fun ⟨⟩ _ h ⟨⟩ _ => h).ensures x
      ((following_iff hfl x.state).mp hx) y hy)

/-- TimeLockFree: on every run from safe following, whatever is decided, the run can go on past
every time. Every decision can be carried out, since the run stays in the plant's domain and a
flow needs nothing more, and some run gains a full period (`llc_gain`). -/
theorem llc_timeLockFree (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {f l : Car} (hfl : f ≠ l) :
    ∀ x, Following b B f l x.state →
      ∀ y ∈ SetM.run ((llc A b B ε hA hb hbB f l).program x),
        (llc A b B ε hA hb hbB f l).TimeLockFree y :=
  fun x hx y hy => (llc A b B ε hA hb hbB f l).timeLockFree_of_uniform ε.2
    (llc_gain A b B ε hA hb hbB hfl)
    fun _ _ _ _ => ((following_iff hfl y.state).mp (llc_safe A b B ε hA hb hbB f l x hx y hy)).2

/-- Safe following is satisfiable: a stopped follower one unit behind a stopped leader. -/
theorem following_satisfiable {b B : ℝ} {f l : Car} (hfl : f ≠ l) :
    ∃ state, Following b B f l state := by
  let x : Car → ℝ := fun i => if i = l then 1 else 0
  have hxf : x f = 0 := by simp [x, hfl]
  have hxl : x l = 1 := by simp [x]
  refine ⟨(x, fun _ => 0), ?_⟩
  change f.IsBehind l b B x fun _ => 0
  refine ⟨by rw [hxf, hxl]; norm_num, fun _ => ⟨by rw [hxf, hxl]; norm_num, ?_, le_rfl, le_rfl⟩⟩
  rw [hxf, hxl]
  norm_num

/-- Safe following can fail: the follower ahead of the leader. -/
theorem following_falsifiable {b B : ℝ} {f l : Car} (hfl : f ≠ l) :
    ∃ state, ¬ Following b B f l state := by
  let x : Car → ℝ := fun i => if i = f then 1 else 0
  have hxf : x f = 1 := by simp [x]
  have hxl : x l = 0 := by simp [x, Ne.symm hfl]
  refine ⟨(x, fun _ => 0), fun h => ?_⟩
  have h' : x f ≤ x l := h.1
  rw [hxf, hxl] at h'
  norm_num at h'

/-- FM11's local lane control, verified with safe following as precondition and postcondition:
- `safe`: every run from safe following keeps it (`llc_safe`);
- `timeLockFree`: whatever is decided on such a run, it can go on past every time
  (`llc_timeLockFree`);
- `nontrivial`: safe following can hold (`following_satisfiable`) and can fail
  (`following_falsifiable`). -/
theorem llc_verified (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {f l : Car} (hfl : f ≠ l) :
    (llc A b B ε hA hb hbB f l).Verified
      (pre := fun x => Following b B f l x.state)
      (post := fun x => Following b B f l x.state) where
  safe := llc_safe A b B ε hA hb hbB f l
  timeLockFree := llc_timeLockFree A b B ε hA hb hbB hfl
  nontrivial :=
    let ⟨s, hs⟩ := following_satisfiable (b := b) (B := B) hfl
    let ⟨s', hs'⟩ := following_falsifiable (b := b) (B := B) hfl
    ⟨⟨(), fun _ => 0, s, 0⟩, ⟨(), fun _ => 0, s', 0⟩, hs, hs'⟩

/-! ## Cars that drive forward

`glc`, `lhc` and `ghc` share the plant `carsPlant` and the controller of a car in a lane,
`ctrlCar`. What they share is proved once here: what the controllers may command, that a period of
motion keeps a lane safe when every car of the lane chose as FM11's controller allows, and that
braking every moving car gains a period. -/

/-! ### What the controllers may command -/

/-- With FM11's guard, a command of `ctrlCar` is a choice that FM11's lane proofs allow
(`CarChoice`). -/
@[spec] theorem ctrlCar_spec (A b B ε : ℝ) (cars : Finset Car) (i : Car) (x v : Car → ℝ) :
    ⦃True⦄ ctrlCar A b B (Safe_ε A b B ε) cars i x v
    ⦃fun ai => CarChoice A b B ε cars i x v ai⦄ := by
  unfold ctrlCar
  vcgen (errorOnMissingSpec := false)
  · exact Or.inl ‹_›
  · rename_i hLead hSafe hAcc
    exact Or.inr (Or.inl ⟨_, hLead.2.1, hLead, hSafe, hAcc⟩)
  · exact Or.inr (Or.inr ⟨‹_›, rfl⟩)

/-- Every command of the controller of a lane gives every car of the lane a choice that FM11's lane
proofs allow. -/
theorem laneController_spec (A b B ε : ℝ) (cars : Finset Car) (x v : Car → ℝ) :
    ⦃True⦄ laneController A b B ε cars x v
    ⦃fun a => ∀ i ∈ cars, CarChoice A b B ε cars i x v (a i)⦄ := by
  unfold laneController
  vcgen invariants
  | inv1 => fun pref _ a => ∀ j ∈ pref, CarChoice A b B ε cars j x v (a j)
  case vc1 => exact absurd ‹_ ∈ []› List.not_mem_nil
  case vc2 =>
    rename_i hInv i hi
    exact hInv i (Finset.mem_toList.mpr hi)
  case vc3 =>
    rename_i pref cur _ _ r hInv hai
    intro j hj
    by_cases hjc : j = cur
    · subst hjc
      simpa only [a, Function.update_self] using hai
    · simp only [a, Function.update_of_ne hjc]
      exact hInv j (by simpa [hjc] using hj)

/-- Every command of the controller of the highway gives every active car an acceleration that the
controller of every lane it occupies allows, and every other car `0`. -/
theorem ghcController_spec (A b B : ℝ) (lanes : Finset Lane)
    (guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop) (cars : Lane → Finset Car)
    (x v : Car → ℝ) :
    ⦃True⦄ ghcController A b B lanes guard cars x v
    ⦃fun a => (∀ i ∈ lanes.biUnion cars, ∀ l ∈ lanes, i ∈ cars l →
        a i ∈ SetM.run (ctrlCar A b B guard (cars l) i x v)) ∧
      ∀ i, i ∉ lanes.biUnion cars → a i = 0⦄ := by
  unfold ghcController
  vcgen (errorOnMissingSpec := false) invariants
  | inv1 => fun pref _ a => (∀ j ∈ pref, ∀ l ∈ lanes, j ∈ cars l →
        a j ∈ SetM.run (ctrlCar A b B guard (cars l) j x v)) ∧ ∀ j, j ∉ pref → a j = 0
  | inv2 _ i _ _ _ ai => fun pref _ _ =>
      ∀ l ∈ pref, i ∈ cars l → ai ∈ SetM.run (ctrlCar A b B guard (cars l) i x v)
  case vc1 => exact absurd ‹_ ∈ []› List.not_mem_nil
  case vc2 => rfl
  case vc3 =>
    rename_i hInv i hi l hl hil
    exact hInv.1 i (Finset.mem_toList.mpr hi) l hl hil
  case vc4 =>
    rename_i hInv i hi
    exact hInv.2 i (mt Finset.mem_toList.mp hi)
  case vc5 => exact absurd ‹_ ∈ []› List.not_mem_nil
  case vc6 =>
    rename_i pref cur _ _ _ hInv _ hLanes
    refine ⟨fun j hj l hl hjl => ?_, fun j hj => ?_⟩
    · by_cases hjc : j = cur
      · subst hjc
        simp only [a_res, Function.update_self]
        exact hLanes l (Finset.mem_toList.mpr hl) hjl
      · simp only [a_res, Function.update_of_ne hjc]
        exact hInv.1 j (by simpa [hjc] using hj) l hl hjl
    · have hjc : j ≠ cur := fun h => hj (by simp [h])
      simp only [a_res, Function.update_of_ne hjc]
      exact hInv.2 j fun h => hj (by simp [h])
  case vc7 =>
    rename_i hInner _ hAi
    intro l hl hil
    rcases List.mem_append.mp hl with hl | hl
    · exact hInner l hl hil
    · obtain rfl := List.mem_singleton.mp hl
      exact hAi
  case vc8 =>
    rename_i hInner hNot
    intro l hl hil
    rcases List.mem_append.mp hl with hl | hl
    · exact hInner l hl hil
    · obtain rfl := List.mem_singleton.mp hl
      exact absurd hil hNot

/-- A car may brake with `B` while it moves, and stay stopped otherwise. -/
theorem brake_mem_ctrlCar {A b B : ℝ} (hbB : b ≤ B)
    {guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop} {cars : Finset Car} {i : Car}
    {x v : Car → ℝ} (hv : 0 ≤ v i) :
    (if 0 < v i then -B else 0) ∈ SetM.run (ctrlCar A b B guard cars i x v) := by
  split_ifs with hMoving
  · setm_mem
  · have : v i = 0 := le_antisymm (not_lt.mp hMoving) hv
    setm_mem

/-- The controller of a lane may brake every moving car of the lane with `B`. -/
theorem brake_mem_laneController (A b B ε : ℝ) (hbB : b ≤ B) (cars : Finset Car)
    (x v : Car → ℝ) (hDom : ∀ i ∈ cars, 0 ≤ v i) :
    (fun i => if i ∈ cars ∧ 0 < v i then -B else 0) ∈
      SetM.run (laneController A b B ε cars x v) := by
  unfold laneController
  simp only [bind_pure]
  refine mem_forIn_update_of _ (Finset.nodup_toList _) _ _ (fun i hi r => ?_) fun i hi => ?_
  · have hi : i ∈ cars := Finset.mem_toList.mp hi
    simp only [hi, true_and]
    have := brake_mem_ctrlCar (A := A) (guard := Safe_ε A b B ε) (cars := cars) hbB (x := x)
      (hDom i hi)
    setm_mem
  · simp [Finset.mem_toList.not.mp hi]

/-- The controller of the highway may brake every moving active car with `B`. -/
theorem brake_mem_ghcController (A b B : ℝ) (hbB : b ≤ B) (lanes : Finset Lane)
    (guard : (Car → ℝ) → (Car → ℝ) → Car → Car → Prop) (cars : Lane → Finset Car)
    (x v : Car → ℝ) (hDom : ∀ i ∈ lanes.biUnion cars, 0 ≤ v i) :
    (fun i => if i ∈ lanes.biUnion cars ∧ 0 < v i then -B else 0) ∈
      SetM.run (ghcController A b B lanes guard cars x v) := by
  unfold ghcController
  simp only [bind_pure]
  refine mem_forIn_update_of _ (Finset.nodup_toList _) _ _ (fun i hi r => ?_) fun i hi => ?_
  · have hi : i ∈ lanes.biUnion cars := Finset.mem_toList.mp hi
    simp only [hi, true_and]
    have := fun c => brake_mem_ctrlCar (A := A) (guard := guard) (cars := c) hbB (x := x)
      (hDom i hi)
    setm_mem
  · simp [Finset.mem_toList.not.mp hi]

/-! ### Safety of a lane -/

/-- The one flow fact: a period of motion keeps a lane safe when every car of the lane chose as
FM11's controller allows (`CarChoice`), whatever other cars move with it. Every car is a follower
of every car ahead of it (`carChoice_follower`), so `follower_staysSafe` applies pair by pair. -/
theorem flow_keeps_laneSafe {K : Type} {active : K → Finset Car} {A b B : ℝ} (hA : 0 ≤ A)
    (hb : 0 < b) (hbB : b ≤ B) {ε : PosReal} {k : K} {lane : Finset Car}
    (hLane : lane ⊆ active k) {x v : Car → ℝ} {a : Accel} (hSafe : LaneSafe lane b B x v)
    (hChoice : ∀ i ∈ lane, CarChoice A b B ε lane i x v (a i)) :
    (carsPlant active).StaysIn (fun (x, v) => LaneSafe lane b B x v) ε k a (x, v) := by
  have hMoves (i j : Car) (hi : i ∈ lane) (hj : j ∈ lane) :
      MovesForward (carsPlant active) k i j :=
    ⟨⟨_, Finset.mem_coe.mpr (hLane hi), Finset.mem_coe.mpr (hLane hj), fun _ => rfl⟩,
      fun _ h => ⟨h i (hLane hi), h j (hLane hj)⟩⟩
  have hForward : (carsPlant active).StaysIn (carsPlant active |>.domain k) ε k a (x, v) :=
    dW fun _ h => h.2
  rintro s₀ hs₀ ⟨⟨x₁, v₁⟩, t₁⟩ hEvol
  have hVel : ∀ i ∈ lane, 0 ≤ v₁ i := fun i hi => hForward s₀ hs₀ _ hEvol i (hLane hi)
  -- Every car stays safely behind every car ahead of it.
  have hPairs : ∀ i ∈ lane, ∀ j ∈ lane, x i < x j → i.IsBehind j b B x₁ v₁ := by
    intro i hi j hj hij
    have hne : i ≠ j := fun h => lt_irrefl _ (h ▸ hij)
    obtain ⟨hLt, hStop, -, -⟩ :=
      (laneSafe_pairwise lane b B hb hbB x v hSafe i hi j hj hij.le).2 hne
    have hAfter : Safe b B i j (x₁, v₁) :=
      follower_staysSafe (hMoves i j hi hj) hA hb hbB ⟨hLt, hStop⟩
        (carChoice_bounds A b B ε lane j x v (a j) hA hb hbB (hChoice j hj)).1
        (carChoice_follower A b B ε lane i j x v (a i) hb hbB hSafe hj hij (hChoice i hi))
        s₀ hs₀ _ hEvol
    exact ⟨hAfter.1.le, fun _ => ⟨hAfter.1, hAfter.2, hVel i hi, hVel j hj⟩⟩
  have hOrdered : ∀ i ∈ lane, ∀ j ∈ lane, i ≠ j →
      i.IsBehind j b B x₁ v₁ ∨ j.IsBehind i b B x₁ v₁ := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne (hSafe.2.1 i hi j hj hne) with hij | hji
    · exact Or.inl (hPairs i hi j hj hij)
    · exact Or.inr (hPairs j hj i hi hji)
  refine ⟨hVel, fun i hi j hj hne => ?_, fun i hi j hj hLeader => ?_⟩
  · rcases hOrdered i hi j hj hne with hij | hji
    · exact ne_of_lt (hij.2 hne).1
    · exact ne_of_gt (hji.2 hne.symm).1
  · have hne : i ≠ j := by grind
    rcases hOrdered i hi j hj hne with hij | hji
    · exact hij
    · have hji' := (hji.2 hne.symm).1
      grind

/-! ### Divergence -/

/-- The command that brakes every moving car of `active k` with `B` and keeps every stopped car
stopped. -/
def brakeAll {K : Type} (active : K → Finset Car) (B : ℝ) (k : K) (v : Car → ℝ) : Accel :=
  fun i => if i ∈ active k ∧ 0 < v i then -B else 0

/-- A cycle in which the context stays and every car brakes with `brakeAll`, for a duration `d` of
at most one period in which no moving car stops before its end. -/
private theorem brakeAll_step {K : Type} {active : K → Finset Car}
    (m : SimpleTimeTriggeredModel (carsPlant active)) {B : ℝ} (hB : 0 ≤ B)
    (hReset : ∀ k c s, m.reset k c s = s)
    (hBrake : ∀ k c x v t, (∀ i ∈ active k, 0 ≤ v i) →
      brakeAll active B k v ∈ SetM.run (m.controller k c (x, v) t))
    (k : K) (u : Accel) (x v : Car → ℝ) (t d : ℝ)
    (hDom : ∀ i ∈ active k, 0 ≤ v i) (hd : 0 ≤ d) (hdε : d ≤ m.period)
    (hStops : ∀ i ∈ active k, 0 < v i → B * d ≤ v i) :
    let a := brakeAll active B k v
    ⟨k, a, ((fun i => x i + v i * d + a i * d ^ 2 / 2), (fun i => v i + a i * d)), t + d⟩ ∈
      SetM.run (m.step ⟨k, u, (x, v), t⟩) := by
  intro a
  -- No car's velocity becomes negative before the end.
  have hForward : ∀ s ∈ Set.Icc 0 d, ∀ i ∈ active k, 0 ≤ v i + a i * s := by
    intro s hs i hi
    by_cases hv : 0 < v i
    · rw [show a i = -B from ite_eq_left ⟨hi, hv⟩]
      nlinarith [hStops i hi hv, hs.1, hs.2]
    · rw [show a i = 0 from ite_eq_right fun h => hv h.2, zero_mul, add_zero]
      exact hDom i hi
  have hEvol := constantAcceleration_evolution (active k : Set Car) a x v
    ((carsPlant active).domain k) d hForward
  exact m.mem_step_of_evolution (traj := fun s => ((fun i => x i + v i * s + a i * s ^ 2 / 2),
      (fun i => v i + a i * s))) ⟨k, u, (x, v), t⟩ (m.environment_stays k (x, v))
    (hBrake k u x v t hDom) hd hdε (by rw [hReset]; exact hEvol)

/-- From every state of the domain some run gains a full period (`gain_of_rank`, with the number
of moving cars as rank), when the controller may brake every moving car: every cycle either lasts
a full period or ends when the slowest moving car stops, and stopped cars stay stopped. -/
theorem brakeAll_gain {K : Type} {active : K → Finset Car}
    (m : SimpleTimeTriggeredModel (carsPlant active)) {B : ℝ} (hB : 0 < B)
    (hReset : ∀ k c s, m.reset k c s = s)
    (hBrake : ∀ k c x v t, (∀ i ∈ active k, 0 ≤ v i) →
      brakeAll active B k v ∈ SetM.run (m.controller k c (x, v) t)) :
    ∀ x : Config K Accel OdeSt, (carsPlant active).domain x.context x.state →
      ∃ y ∈ SetM.run (m.program x), x.time + m.period ≤ y.time := by
  refine m.gain_of_rank
    (fun ⟨k, _, (_, v), _⟩ => ((active k).filter (fun i => 0 < v i)).card) ?_
  rintro ⟨k, u, ⟨x, v⟩, t⟩ hDom
  -- Where no moving car would stop within a period, one braking cycle lasts a full period.
  by_cases hLong : ∀ i ∈ active k, 0 < v i → B * m.period ≤ v i
  · exact ⟨_, brakeAll_step m hB.le hReset hBrake k u x v t m.period hDom m.period.2.le le_rfl
      hLong, Or.inl le_rfl⟩
  -- Some moving car stops within a period: brake until the slowest one stops.
  push Not at hLong
  obtain ⟨i₀, hi₀, hvi₀, hShort⟩ := hLong
  let moving := (active k).filter (fun i => 0 < v i)
  obtain ⟨j, hj, hMin⟩ := moving.exists_min_image v ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hvi₀⟩⟩
  obtain ⟨-, hvj⟩ := Finset.mem_filter.mp hj
  have hvj₀ : v j ≤ v i₀ := hMin i₀ (Finset.mem_filter.mpr ⟨hi₀, hvi₀⟩)
  let d := v j / B
  have hBd : B * d = v j := mul_div_cancel₀ _ hB.ne'
  have hd : 0 ≤ d := (div_pos hvj hB).le
  have hdε : d ≤ m.period := (div_le_iff₀' hB).mpr (by linarith)
  have hStep := brakeAll_step m hB.le hReset hBrake k u x v t d hDom hd hdε
    fun i hi hv => hBd ▸ hMin i (Finset.mem_filter.mpr ⟨hi, hv⟩)
  set a : Accel := brakeAll active B k v with ha
  -- After the cycle the moving cars are among the moving ones before, without `j`.
  have hFewer : ((active k).filter (fun i => 0 < v i + a i * d)) ⊆ moving.erase j := by
    intro i hi
    obtain ⟨hiAct, hvi'⟩ := Finset.mem_filter.mp hi
    by_cases hv : 0 < v i
    · refine Finset.mem_erase.mpr ⟨fun hij => ?_, Finset.mem_filter.mpr ⟨hiAct, hv⟩⟩
      subst hij
      rw [show a i = -B from ite_eq_left ⟨hiAct, hv⟩] at hvi'
      linarith
    · rw [show a i = 0 from ite_eq_right fun h => hv h.2, zero_mul, add_zero] at hvi'
      exact absurd hvi' hv
  refine ⟨_, hStep, Or.inr ?_⟩
  have hErase := Finset.card_le_card hFewer
  rw [Finset.card_erase_of_mem hj] at hErase
  have hMoving : 0 < moving.card := Finset.card_pos.mpr ⟨j, hj⟩
  change ((active k).filter (fun i => 0 < v i + a i * d)).card < moving.card
  omega

/-! ## Global lane control -/

/-- Every car of the lane braking is a command of the controller. -/
theorem glc_brake (A b B : ℝ) (ε : PosReal) (hbB : b ≤ B) (cars : Finset Car) :
    ∀ k c x v t, (∀ i ∈ cars, 0 ≤ v i) →
      brakeAll (fun _ : Unit => cars) B k v ∈
        SetM.run ((glc A b B ε hbB cars).controller k c (x, v) t) :=
  fun _ _ x v _ hDom => brake_mem_laneController A b B ε hbB cars x v hDom

/-- The safety argument of global lane control: the controller keeps the lane safe. -/
theorem glc_safety (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (cars : Finset Car) :
    (glc A b B ε hbB cars).Safety (fun _ _ (x, v) => LaneSafe cars b B x v) where
  controller := by
    rintro _ _ ⟨x, v⟩ _ hInv a ha
    exact flow_keeps_laneSafe hA hb hbB subset_rfl hInv
      ((laneController_spec A b B ε cars x v).le_wp trivial a ha)

/-- Global lane control, verified from a safe lane: the lane stays safe, so every car is safely
behind all its successive leaders (`laneSafe_star`). -/
theorem glc_verified (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {cars : Finset Car} (hCars : cars.Nonempty) :
    (glc A b B ε hbB cars).Verified
      (pre := fun x => SafeLane b B cars x.state)
      (post := fun x => SafeLaneStar b B cars x.state) where
  safe := by
    rintro ⟨k, c, ⟨x, v⟩, t⟩ hSafe ⟨k', c', ⟨x', v'⟩, t'⟩ hy
    have hLane : LaneSafe cars b B x' v' :=
      (glc_safety A b B ε hA hb hbB cars).ensures ⟨k, c, (x, v), t⟩ hSafe _ hy
    exact ⟨hLane, laneSafe_star cars b B hb hbB x' v' hLane⟩
  timeLockFree := by
    rintro ⟨k, c, ⟨x, v⟩, t⟩ hSafe y hy
    have hSafe' := (glc_safety A b B ε hA hb hbB cars).ensures ⟨k, c, (x, v), t⟩ hSafe y hy
    obtain ⟨k', c', ⟨x', v'⟩, t'⟩ := y
    refine (glc A b B ε hbB cars).timeLockFree_of_uniform ε.2
      (brakeAll_gain _ (hb.trans_le hbB) (fun _ _ _ => rfl) (glc_brake A b B ε hbB cars))
      fun _ hk _ _ => ?_
    obtain rfl := Set.mem_singleton_iff.mp hk
    exact hSafe'.1
  nontrivial := by
    obtain ⟨i, hi⟩ := hCars
    refine ⟨⟨(), fun _ => 0, (fun j => j, fun _ => 0), 0⟩,
      ⟨(), fun _ => 0, (fun _ => 0, fun _ => -1), 0⟩, ?_, fun h => ?_⟩
    · refine ⟨fun _ _ => le_rfl, fun j _ k _ hjk => ?_, fun j _ l _ hLead => ?_⟩
      · exact fun h => hjk (Nat.cast_injective h)
      · exact ⟨hLead.2.2.1.le, fun _ => ⟨hLead.2.2.1, by simpa using hLead.2.2.1, le_rfl, le_rfl⟩⟩
    · have := h.1.1 i hi
      norm_num at this

/-! ## Local highway control -/

set_option experimental.intrinsic true in
/-- `lhcUpdate` with its loop invariants: cars leaving and entering keep the lane safe. -/
def lhcUpdate' (b B : ℝ) (cars : Finset Car) (x v : Car → ℝ) : SetM (Finset Car)
    requires (0 < b ∧ b ≤ B) ∧ LaneSafe cars b B x v
    ensures D => LaneSafe D b B x v
    := do
  let mut cars := cars
  let j ← choose ℕ
  for _ in [:j]
      invariant _pref _suff => (0 < b ∧ b ≤ B) ∧ LaneSafe cars b B x v do
    cars ← delete' cars b B x v
  let j' ← choose ℕ
  for _ in [:j']
      invariant _pref _suff => (0 < b ∧ b ≤ B) ∧ LaneSafe cars b B x v do
    cars ← create' cars b B x v
  return cars

theorem lhcUpdate_eq (b B : ℝ) (cars : Finset Car) (x v : Car → ℝ) :
    lhcUpdate b B cars x v = lhcUpdate' b B cars x v := rfl

/-- Every car of the lane braking is a command of the controller. -/
theorem lhc_brake (A b B : ℝ) (ε : PosReal) (hbB : b ≤ B) :
    ∀ cars c x v t, (∀ i ∈ cars, 0 ≤ v i) →
      brakeAll (fun cars : Finset Car => cars) B cars v ∈
        SetM.run ((lhc A b B ε hbB).controller cars c (x, v) t) :=
  fun cars _ x v _ hDom => brake_mem_laneController A b B ε hbB cars x v hDom

/-- The safety argument of local highway control: cars leaving and entering keep the lane safe,
and so does the controller. -/
theorem lhc_safety (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) :
    (lhc A b B ε hbB).Safety (fun cars _ (x, v) => LaneSafe cars b B x v) where
  environment := by
    rintro cars _ ⟨x, v⟩ hInv cars' hUpd
    exact (lhcUpdate'.spec b B cars x v).le_wp ⟨⟨hb, hbB⟩, hInv⟩ cars' hUpd
  controller := by
    rintro cars _ ⟨x, v⟩ _ hInv a ha
    exact flow_keeps_laneSafe hA hb hbB subset_rfl hInv
      ((laneController_spec A b B ε cars x v).le_wp trivial a ha)

/-- Local highway control, verified from a safe lane: the lane stays safe whichever cars it
holds, so every car is safely behind all its successive leaders (`laneSafe_star`). -/
theorem lhc_verified (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B) :
    (lhc A b B ε hbB).Verified
      (pre := fun x => SafeLane b B x.context x.state)
      (post := fun x => SafeLaneStar b B x.context x.state) where
  safe := by
    rintro ⟨k, c, ⟨x, v⟩, t⟩ hSafe ⟨k', c', ⟨x', v'⟩, t'⟩ hy
    have hLane : LaneSafe k' b B x' v' :=
      (lhc_safety A b B ε hA hb hbB).ensures ⟨k, c, (x, v), t⟩ hSafe _ hy
    exact ⟨hLane, laneSafe_star k' b B hb hbB x' v' hLane⟩
  timeLockFree := by
    rintro ⟨k, c, ⟨x, v⟩, t⟩ hSafe y hy
    have hSafe' := (lhc_safety A b B ε hA hb hbB).ensures ⟨k, c, (x, v), t⟩ hSafe y hy
    obtain ⟨k', c', ⟨x', v'⟩, t'⟩ := y
    refine (lhc A b B ε hbB).timeLockFree_of_uniform ε.2
      (brakeAll_gain _ (hb.trans_le hbB) (fun _ _ _ => rfl) (lhc_brake A b B ε hbB))
      fun cars' hUpd _ _ => ?_
    exact ((lhcUpdate'.spec b B k' x' v').le_wp ⟨⟨hb, hbB⟩, hSafe'⟩ cars' hUpd).1
  nontrivial :=
    ⟨⟨∅, fun _ => 0, (fun _ => 0, fun _ => 0), 0⟩, ⟨{0}, fun _ => 0, (fun _ => 0, fun _ => -1), 0⟩,
      ⟨by simp, by simp, by simp⟩, fun h => by
        have := h.1.1 0 (Finset.mem_singleton_self 0)
        norm_num at this⟩

/-! ## Global highway control -/

/-! ### Safety -/

theorem ghcUpdate_preserves_safeHighway {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    {lanes : Finset Lane} {cars cars' : Lane → Finset Car} {x v : Car → ℝ}
    (hSafe : SafeHighway b B lanes cars (x, v))
    (hUpd : cars' ∈ SetM.run (ghcUpdate b B lanes cars x v)) :
    SafeHighway b B lanes cars' (x, v) := by
  simp only [ghcUpdate, mem_run_bind] at hUpd
  obtain ⟨cars₁, hDel, hCre⟩ := hUpd
  have hSafe₁ := (delete_l'.spec lanes cars b B x v).le_wp ⟨⟨hb, hbB⟩, hSafe⟩ cars₁ hDel
  exact (create_l'.spec lanes cars₁ b B x v).le_wp ⟨⟨hb, hbB⟩, hSafe₁⟩ cars' hCre

/-- The safety argument of global highway control: two obligations, each a few lines. A period of
motion keeps every lane safe, lane by lane (`flow_keeps_laneSafe`). -/
theorem ghc_safety (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (lanes : Finset Lane) :
    (ghc A b B ε hbB lanes).Safety (fun cars _ st => SafeHighway b B lanes cars st) where
  environment := by
    rintro cars _ ⟨x, v⟩ hInv cars' hUpd
    exact ghcUpdate_preserves_safeHighway hb hbB hInv hUpd
  controller := by
    rintro cars u ⟨x, v⟩ _ hInv a ha
    obtain ⟨hAct, -⟩ :=
      (ghcController_spec A b B lanes (Safe_ε A b B ε) cars x v).le_wp trivial a ha
    intro s₀ hs₀ s₁ hEvol l hl
    exact flow_keeps_laneSafe hA hb hbB (Finset.subset_biUnion_of_mem cars hl) (hInv l hl)
      (fun i hi => (ctrlCar_spec A b B ε (cars l) i x v).le_wp trivial (a i)
        (hAct i (Finset.mem_biUnion.mpr ⟨l, hl, hi⟩) l hl hi)) s₀ hs₀ s₁ hEvol

/-- Every run of global highway control keeps every lane safe. -/
theorem ghc_safe (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (lanes : Finset Lane) (x : Config (Lane → Finset Car) Accel OdeSt)
    (hSafe : SafeHighway b B lanes x.context x.state) :
    ∀ y ∈ SetM.run ((ghc A b B ε hbB lanes).program x),
      SafeHighway b B lanes y.context y.state :=
  (ghc_safety A b B ε hA hb hbB lanes).ensures x hSafe

/-! ### Divergence -/

/-- Every active car braking is a command of the controller. -/
theorem ghc_brake (A b B : ℝ) (ε : PosReal) (hbB : b ≤ B) (lanes : Finset Lane) :
    ∀ cars c x v t, (∀ i ∈ lanes.biUnion cars, 0 ≤ v i) →
      brakeAll (fun cars : Lane → Finset Car => lanes.biUnion cars) B cars v ∈
        SetM.run ((ghc A b B ε hbB lanes).controller cars c (x, v) t) :=
  fun cars _ x v _ hDom => brake_mem_ghcController A b B hbB lanes _ cars x v hDom

/-- From a safe highway, whatever the environment and the controller decide, the run can go on
past every time: the environment keeps every lane safe, so every car it admits drives forward
and every decision can be carried out, and from every state of the domain some run gains a full
period (`brakeAll_gain`). -/
theorem ghc_timeLockFree (A b B : ℝ) (ε : PosReal) (hb : 0 < b) (hbB : b ≤ B)
    (lanes : Finset Lane) :
    ∀ x, SafeHighway b B lanes x.context x.state → (ghc A b B ε hbB lanes).TimeLockFree x := by
  rintro ⟨cars, u, ⟨x, v⟩, t⟩ hSafe
  refine (ghc A b B ε hbB lanes).timeLockFree_of_uniform ε.2
    (brakeAll_gain _ (hb.trans_le hbB) (fun _ _ _ => rfl) (ghc_brake A b B ε hbB lanes))
    fun cars' hUpd _ _ i hi => ?_
  obtain ⟨l, hl, hil⟩ := Finset.mem_biUnion.mp hi
  exact (ghcUpdate_preserves_safeHighway hb hbB hSafe hUpd l hl).1 i hil

/-! ### The verified claim -/

/-- Global highway control, verified from a safe highway:
- `safe`: every run from a safe highway keeps every lane safe (`ghc_safe`), so in every lane each
  car is safely behind all its successive leaders (`laneSafe_star`);
- `timeLockFree`: whatever is decided on such a run, it can go on past every time
  (`ghc_timeLockFree`);
- `nontrivial`: an empty highway is safe, and a car driving backwards in some lane is not. -/
theorem ghc_verified (A b B : ℝ) (ε : PosReal) (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    {lanes : Finset Lane} (hLanes : lanes.Nonempty) :
    (ghc A b B ε hbB lanes).Verified
      (pre := fun x => SafeHighway b B lanes x.context x.state)
      (post := fun x => SafeHighwayStar b B lanes x.context x.state) where
  safe x hx y hy l hl := by
    obtain ⟨cars, _, ⟨x', v'⟩, _⟩ := y
    have hLane : LaneSafe (cars l) b B x' v' := ghc_safe A b B ε hA hb hbB lanes x hx _ hy l hl
    exact ⟨hLane, laneSafe_star (cars l) b B hb hbB x' v' hLane⟩
  timeLockFree x hx y hy :=
    ghc_timeLockFree A b B ε hb hbB lanes y (ghc_safe A b B ε hA hb hbB lanes x hx y hy)
  nontrivial := by
    obtain ⟨l, hl⟩ := hLanes
    refine ⟨⟨fun _ => ∅, fun _ => 0, (fun _ => 0, fun _ => 0), 0⟩,
      ⟨fun _ => {0}, fun _ => 0, (fun _ => 0, fun _ => -1), 0⟩, ?_, fun h => ?_⟩
    · intro l _
      exact ⟨by simp, by simp, by simp⟩
    · have := (h l hl).1.1 0 (Finset.mem_singleton_self 0)
      norm_num at this

end FM11.Structured
