import CPSLib.Examples.FM11.Direct.Model
import CPSLib.Examples.FM11.Lemmas
import CPSLib.Tactic.OdeDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Highway Car Control Case Study (FM11): safety proofs of the programs

This file imports the program models and the shared lemmas (`CPSLib.Examples.FM11.Lemmas`),
not `Challenge.lean`, and proves the four challenge statements: FM11's Propositions 1 to 3 and
Theorem 1. Each program is restated with loop invariants (`llc'`, `glc'`, `lhc'`, `ghc'`), shown
equal to the original (`llc_eq` and the others), and proved by `vcgen`.

The flow facts come first, about FM11's motion `dyn`:
- One motion segment keeps the stopping margin of a follower that brakes
  (`braking_phase_safe`) or that passed the response-time test (`response_phase_safe`), and so
  keeps it behind its leader (`dyn_local_spec`).
- One motion segment keeps a lane safe when every car's acceleration is a permitted choice
  (`CarChoice`, `dyn_laneSafe`).
-/

noncomputable section

open CPSLib
open Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true
namespace FM11.Direct

/-! ## The motion -/

/-- A trajectory cannot cross zero if its derivative points strictly inward there. -/
theorem no_cross (T : ℝ) (hT : 0 ≤ T) (f f' : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (f' t) (Set.Icc 0 T) t)
    (h0 : f 0 < 0) (hin : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t → f' t < 0) : f T < 0 := by
  have hc : ContinuousOn f (Set.Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) hc
  by_contra hbad
  have hft : 0 ≤ f t := (not_lt.mp hbad).trans (hm ⟨hT, le_rfl⟩)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith)
  have hcone : (0 : ℝ) - t ∈ posTangentConeAt (Set.Icc 0 T) t :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0 : ℝ) T).segment_subset ht ⟨le_rfl, hT⟩)
  have hsign := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos
    (hd t ht).hasFDerivWithinAt hcone
  have hmul : -t * f' t ≤ 0 := by simpa using hsign
  nlinarith [hin t ht hft]

@[simp] def stoppingMargin (b B : ℝ) (f l : Car) : xva × ℝ → ℝ
  | ((x, v, _), _) => 2 * b * B * (x l - x f) + b * v l ^ 2 - B * v f ^ 2

@[simp] def responseMargin (A b B ε : ℝ) (f l : Car) : xva × ℝ → ℝ
  | ((x, v, a), t) => stoppingMargin b B f l ((x, v, a), t) -
      B * (A + b) * (A * (ε - t) ^ 2 + 2 * (ε - t) * v f)

theorem stoppingMargin_hasPrime (cars : Finset Car) (b B : ℝ) (f l : Car)
    (hf : f ∈ cars) (hl : l ∈ cars) (D : xva × ℝ → Prop) :
    HasPrime (Evolvable.denotation (motion cars, time)) D
      (stoppingMargin b B f l)
      (fun ((_, v, a), _) => 2 * b * v l * (B + a l) - 2 * B * v f * (b + a f)) := by
  ode_deriv [stoppingMargin, motion, time]

theorem responseMargin_hasPrime (cars : Finset Car) (A b B ε : ℝ) (f l : Car)
    (hf : f ∈ cars) (hl : l ∈ cars) (D : xva × ℝ → Prop) :
    HasPrime (Evolvable.denotation (motion cars, time)) D
      (responseMargin A b B ε f l)
      (fun ((_, v, a), t) => 2 * b * v l * (B + a l) +
        2 * B * (A - a f) * (v f + (A + b) * (ε - t))) := by
  ode_deriv [responseMargin, stoppingMargin, motion, time]

/-- Accelerations are constant during each continuous phase. -/
theorem acceleration_preserved (cars : Finset Car) (ε value : ℝ) (i : Car) (hi : i ∈ cars) :
    (fun ((_, _, a), _) => a i = value)
    [[evolve (motion cars, time) (domain ε cars)]]
    (fun ((_, _, a), _) => a i = value) := by
  have hinvariant := dIeq (ode := (motion cars, time)) (domain := domain ε cars)
    (pre := fun ((_, _, a), _) => a i = value)
    (fun ((_, _, a), _) => a i - value) (fun _ => 0)
    (by ode_deriv [motion, time]) (fun _ h => sub_eq_zero.mpr h) (fun _ _ => rfl)
  simpa only [sub_eq_zero] using hinvariant

/-- Braking cannot decrease the stopping-distance margin (Appendix A.1). -/
theorem braking_margin_preserved (cars : Finset Car) (ε b B : ℝ)
    (hb : 0 < b) (hB : 0 < B) (f l : Car) (hf : f ∈ cars) (hl : l ∈ cars) :
    (fun st => 0 < stoppingMargin b B f l st)
    [[evolve (motion cars, time)
      (fun st => let ((_, _, a), _) := st; domain ε cars st ∧ -B ≤ a l ∧ a f ≤ -b)]]
    (fun st => 0 < stoppingMargin b B f l st) := by
  apply dIgt (stoppingMargin b B f l)
    (fun ((_, v, a), _) => 2 * b * v l * (B + a l) - 2 * B * v f * (b + a f))
  · exact stoppingMargin_hasPrime cars b B f l hf hl _
  · exact fun _ h => h
  · intro ((x, v, a), t) h
    have hlead : 0 ≤ 2 * b * v l * (B + a l) :=
      mul_nonneg (mul_nonneg (by positivity) (h.1.1 l hl)) (by linarith [h.2.1])
    have hfollow : 2 * B * v f * (b + a f) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (h.1.1 f hf))
        (by linarith [h.2.2])
    exact sub_nonneg.mpr (hfollow.trans hlead)

/-- The response-time reserve makes every permitted acceleration safe until ε. -/
theorem response_margin_preserved (cars : Finset Car) (A b B ε : ℝ)
    (hA : 0 ≤ A) (hb : 0 < b) (hB : 0 < B)
    (f l : Car) (hf : f ∈ cars) (hl : l ∈ cars) :
    (fun st => 0 < responseMargin A b B ε f l st)
    [[evolve (motion cars, time)
      (fun st => let ((_, _, a), _) := st; domain ε cars st ∧ -B ≤ a l ∧ a f ≤ A)]]
    (fun st => 0 < responseMargin A b B ε f l st) := by
  apply dIgt (responseMargin A b B ε f l)
    (fun ((_, v, a), t) => 2 * b * v l * (B + a l) +
      2 * B * (A - a f) * (v f + (A + b) * (ε - t)))
  · exact responseMargin_hasPrime cars A b B ε f l hf hl _
  · exact fun _ h => h
  · intro ((x, v, a), t) h
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (h.1.1 l hl)) (by linarith [h.2.1]))
      (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h.2.2))
        (add_nonneg (h.1.1 f hf)
          (mul_nonneg (by positivity) (sub_nonneg.mpr h.1.2))))

/-- Positive stopping margin rules out crossing, including at the evolution endpoint. -/
theorem order_preserved (cars : Finset Car) (b B : ℝ) (hb : 0 < b) (hbB : b ≤ B)
    (f l : Car) (hf : f ∈ cars) (hl : l ∈ cars) (D : xva × ℝ → Prop)
    (hD : ∀ st, D st → let ((_, v, _), _) := st;
      0 ≤ v f ∧ 0 ≤ v l ∧ 0 < stoppingMargin b B f l st) :
    (fun ((x, _, _), _) => x f < x l)
    [[evolve (motion cars, time) D]] (fun ((x, _, _), _) => x f < x l) := by
  intro initial hinit
  unfold evolve
  apply Triple.iff.mp (evolveSemantic_spec
    (Q := fun ((x, _, _), _) => x f < x l)
    (Evolvable.denotation (motion cars, time)) D initial)
  intro duration hduration path hevo
  have hp : HasPrime (Evolvable.denotation (motion cars, time)) D
      (fun ((x, _, _), _) => x f - x l) (fun ((_, v, _), _) => v f - v l) := by
    ode_deriv [motion, time]
  apply sub_neg.mp
  apply no_cross duration hduration _ _ (hp path _ hevo.2.2 hevo.2.1)
  · simpa only [hevo.1, sub_neg] using hinit
  · intro t ht hgap
    rcases hD (path t) (hevo.2.1 t ht) with ⟨hvf, hvl, hmargin⟩
    rcases hstate : path t with ⟨⟨xt, vt, a_t⟩, tt⟩
    simp only [hstate] at hvf hvl hmargin hgap ⊢
    by_contra hbad
    have hsq : vt l ^ 2 ≤ vt f ^ 2 := by
      nlinarith
    change 0 < 2 * b * B * (xt l - xt f) + b * vt l ^ 2 - B * vt f ^ 2 at hmargin
    have hdist := mul_nonneg
      (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hb.le)
        (hb.le.trans hbB)) hgap
    nlinarith [mul_nonneg (sub_nonneg.mpr hbB) (sq_nonneg (vt f)),
      mul_nonneg hb.le (sub_nonneg.mpr hsq)]

theorem stoppingMargin_pos_iff (b B : ℝ) (hb : 0 < b) (hB : 0 < B)
    (f l : Car) (st : xva × ℝ) :
    0 < stoppingMargin b B f l st ↔
      (let ((x, v, _), _) := st
       x f + v f ^ 2 / (2 * b) < x l + v l ^ 2 / (2 * B)) := by
  rcases st with ⟨⟨x, v, a⟩, t⟩
  have heq : stoppingMargin b B f l ((x, v, a), t) = 2 * b * B *
      (x l + v l ^ 2 / (2 * B) - (x f + v f ^ 2 / (2 * b))) := by
    dsimp [stoppingMargin]
    field_simp
    ring
  rw [heq, mul_pos_iff_of_pos_left (show 0 < 2 * b * B by positivity), sub_pos]

theorem acceleration_pair_preserved (cars : Finset Car) (ε : ℝ) (f l : Car)
    (hf : f ∈ cars) (hl : l ∈ cars) (P : ℝ → ℝ → Prop) :
    (fun ((_, _, a), _) => P (a f) (a l))
    [[evolve (motion cars, time) (domain ε cars)]]
    (fun ((_, _, a), _) => P (a f) (a l)) := by
  rintro ⟨⟨xi, vi, ai⟩, ti⟩ hpre ⟨⟨xf, vf, af⟩, tf⟩ hrun
  have hfrozen := acceleration_preserved cars ε (ai f) f hf ((xi, vi, ai), ti) rfl
    ((xf, vf, af), tf) hrun
  have hlfrozen := acceleration_preserved cars ε (ai l) l hl ((xi, vi, ai), ti) rfl
    ((xf, vf, af), tf) hrun
  simpa only [hfrozen, hlfrozen] using hpre

theorem behind_of_margin (b B : ℝ) (hb : 0 < b) (hB : 0 < B)
    (f l : Car) (st : xva × ℝ)
    (horder : let ((x, _, _), _) := st; x f < x l)
    (hmargin : 0 < stoppingMargin b B f l st)
    (hvf : let ((_, v, _), _) := st; 0 ≤ v f)
    (hvl : let ((_, v, _), _) := st; 0 ≤ v l) :
    let ((x, v, _), _) := st; f.IsBehind l b B x v := by
  exact ⟨horder.le, fun _ => ⟨horder,
    (stoppingMargin_pos_iff b B hb hB f l st).mp hmargin, hvf, hvl⟩⟩

/-- A positive stopping margin and the velocity domain establish local safety. -/
theorem behind_preserved_of_margin (cars : Finset Car) (b B : ℝ) (hb : 0 < b)
    (hbB : b ≤ B) (f l : Car) (hf : f ∈ cars) (hl : l ∈ cars)
    (D pre : xva × ℝ → Prop)
    (hvel : ∀ st, D st → let ((_, v, _), _) := st; 0 ≤ v f ∧ 0 ≤ v l)
    (hinit : ∀ st, pre st → let ((x, _, _), _) := st; x f < x l)
    (hmargin : pre [[evolve (motion cars, time) D]]
      (fun st => 0 < stoppingMargin b B f l st)) :
    pre [[evolve (motion cars, time) D]]
      (fun ((x, v, _), _) => f.IsBehind l b B x v) := by
  apply dC (cut := fun st => 0 < stoppingMargin b B f l st)
  · exact hmargin
  · apply dC (cut := fun ((x, _, _), _) => x f < x l)
    · intro initial hpre
      exact order_preserved cars b B hb hbB f l hf hl _
        (fun st h => ⟨(hvel st h.1).1, (hvel st h.1).2, h.2⟩)
        initial (hinit initial hpre)
    · apply dW
      intro st h
      exact behind_of_margin b B hb (hb.trans_le hbB) f l st h.2 h.1.2
        (hvel st h.1.1).1 (hvel st h.1.1).2

@[simp] def BrakingPre (b B : ℝ) (f l : Car) (st : xva × ℝ) : Prop :=
  let ((x, _, a), _) := st
  0 < stoppingMargin b B f l st ∧ x f < x l ∧ -B ≤ a l ∧ a f ≤ -b

theorem braking_phase_safe (cars : Finset Car) (ε b B : ℝ) (hb : 0 < b) (hbB : b ≤ B)
    (f l : Car) (hf : f ∈ cars) (hl : l ∈ cars) :
    BrakingPre b B f l [[evolve (motion cars, time) (domain ε cars)]]
      (fun ((x, v, _), _) => f.IsBehind l b B x v) := by
  apply dC (cut := fun ((_, _, a), _) => -B ≤ a l ∧ a f ≤ -b)
  · intro initial hpre
    exact acceleration_pair_preserved cars ε f l hf hl
      (fun af al => -B ≤ al ∧ af ≤ -b) initial hpre.2.2
  · apply behind_preserved_of_margin cars b B hb hbB f l hf hl _ _
    · exact fun st h => ⟨h.1.1 f hf, h.1.1 l hl⟩
    · exact fun _ h => h.2.1
    · intro initial hpre
      exact braking_margin_preserved cars ε b B hb (hb.trans_le hbB) f l hf hl
        initial hpre.1

theorem responseMargin_le_stoppingMargin (cars : Finset Car) (A b B ε : ℝ)
    (hA : 0 ≤ A) (hb : 0 < b) (hB : 0 < B) (f l : Car) (hf : f ∈ cars)
    (st : xva × ℝ) (h : domain ε cars st) :
    responseMargin A b B ε f l st ≤ stoppingMargin b B f l st := by
  rcases st with ⟨⟨x, v, a⟩, t⟩
  have hremaining : 0 ≤ ε - t := sub_nonneg.mpr h.2
  have hvf : 0 ≤ v f := h.1 f hf
  have hreserve : 0 ≤ B * (A + b) * (A * (ε - t) ^ 2 + 2 * (ε - t) * v f) := by
    positivity
  exact sub_le_self _ hreserve

@[simp] def ResponsePre (A b B ε : ℝ) (f l : Car) (st : xva × ℝ) : Prop :=
  let ((x, _, a), _) := st
  0 < responseMargin A b B ε f l st ∧ x f < x l ∧ -B ≤ a l ∧ a f ≤ A

theorem response_phase_safe (cars : Finset Car) (A b B ε : ℝ)
    (hA : 0 ≤ A) (hb : 0 < b) (hbB : b ≤ B)
    (f l : Car) (hf : f ∈ cars) (hl : l ∈ cars) :
    ResponsePre A b B ε f l [[evolve (motion cars, time) (domain ε cars)]]
      (fun ((x, v, _), _) => f.IsBehind l b B x v) := by
  apply dC (cut := fun ((_, _, a), _) => -B ≤ a l ∧ a f ≤ A)
  · intro initial hpre
    exact acceleration_pair_preserved cars ε f l hf hl
      (fun af al => -B ≤ al ∧ af ≤ A) initial hpre.2.2
  · apply behind_preserved_of_margin cars b B hb hbB f l hf hl _ _
    · exact fun st h => ⟨h.1.1 f hf, h.1.1 l hl⟩
    · exact fun _ h => h.2.1
    · intro initial hpre final hrun
      have hresponse := response_margin_preserved cars A b B ε hA hb (hb.trans_le hbB)
        f l hf hl initial hpre.1 final hrun
      have hdomain := SemanticODE.evolveSemantic_domain_at_end
        (Evolvable.denotation (motion cars, time)) _ hrun
      exact hresponse.trans_le
        (responseMargin_le_stoppingMargin cars A b B ε hA hb (hb.trans_le hbB) f l hf
          final hdomain.1)

theorem responseMargin_initial_pos_iff (A b B ε : ℝ) (hb : 0 < b) (hB : 0 < B)
    (f l : Car) (x v a : Car → ℝ) :
    0 < responseMargin A b B ε f l ((x, v, a), 0) ↔ Safe_ε A b B ε x v f l := by
  have heq : responseMargin A b B ε f l ((x, v, a), 0) = 2 * b * B *
      ((x l + v l ^ 2 / (2 * B)) -
        (x f + v f ^ 2 / (2 * b) + (A / b + 1) * (A / 2 * ε ^ 2 + ε * v f))) := by
    dsimp [responseMargin, stoppingMargin]
    field_simp
    ring
  rw [heq, mul_pos_iff_of_pos_left (show 0 < 2 * b * B by positivity), sub_pos]

@[spec] theorem dyn_local_spec (cars : Finset Car) (A b B ε : ℝ) (f l : Car)
    (hf : f ∈ cars) (hl : l ∈ cars) (x v a : Car → ℝ) :
    ⦃(0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧ f.IsBehind l b B x v ∧
      -B ≤ a l ∧ FollowerChoice A b B ε f l x v (a f)⦄
    dyn ε cars x v a
    ⦃fun (x_res, v_res, _) => f.IsBehind l b B x_res v_res⦄ := by
  constructor
  intro h
  unfold dyn
  vcgen (errorOnMissingSpec := false)
  simp only [SetM.wp_pure, binderNameHint]
  by_cases heq : f = l
  · intro final _
    simp [heq]
  · rcases h with ⟨⟨hA, hb, hbB, hε⟩, hbehind, hal, hchoice⟩
    have hmargin := (stoppingMargin_pos_iff b B hb (hb.trans_le hbB) f l
      ((x, v, a), 0)).mpr (hbehind.2 heq).2.1
    rcases hchoice with hbrake | hsafe | hstop
    · exact braking_phase_safe cars ε b B hb hbB f l hf hl ((x, v, a), 0)
        ⟨hmargin, (hbehind.2 heq).1, hal, hbrake.2⟩
    · exact response_phase_safe cars A b B ε hA hb hbB f l hf hl ((x, v, a), 0)
        ⟨(responseMargin_initial_pos_iff A b B ε hb (hb.trans_le hbB) f l x v a).mpr
          hsafe.1, (hbehind.2 heq).1, hal, hsafe.2.2⟩
    · exact response_phase_safe cars 0 b B ε (by norm_num) hb hbB f l hf hl
        ((x, v, a), 0)
        ⟨by simpa [responseMargin, hstop.1] using hmargin,
          (hbehind.2 heq).1, hal, by simp [hstop.2]⟩

theorem dyn_nonnegative (cars : Finset Car) (ε : ℝ) (x v a : Car → ℝ) :
    ⦃True⦄ dyn ε cars x v a ⦃fun (_, v_res, _) => ∀ i ∈ cars, 0 ≤ v_res i⦄ := by
  constructor
  intro _
  unfold dyn
  vcgen (errorOnMissingSpec := false)
  simp only [SetM.wp_pure, binderNameHint]
  apply dW (pre := fun _ => True)
  · intro st h
    exact h.1
  · trivial

theorem dyn_laneSafe (active cars : Finset Car) (hsub : cars ⊆ active)
    (A b B ε : ℝ) (x v a : Car → ℝ) :
    ⦃(0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧ LaneSafe cars b B x v ∧
      (∀ i ∈ cars, CarChoice A b B ε cars i x v (a i))⦄
    dyn ε active x v a
    ⦃fun (x_res, v_res, _) => LaneSafe cars b B x_res v_res⦄ := by
  apply Triple.iff.mpr
  rintro ⟨hp, hsafe, hchoice⟩ ⟨xr, vr, ar⟩ hrun
  rcases hp with ⟨hA, hb, hbB, hε⟩
  have hpairs : ∀ i ∈ cars, ∀ j ∈ cars, x i < x j → i.IsBehind j b B xr vr := by
    intro i hi j hj hij
    exact (dyn_local_spec active A b B ε i j (hsub hi) (hsub hj) x v a).le_wp
      ⟨⟨hA, hb, hbB, hε⟩, laneSafe_pairwise cars b B hb hbB x v hsafe i hi j hj hij.le,
        (carChoice_bounds A b B ε cars j x v (a j) hA hb hbB (hchoice j hj)).1,
        carChoice_follower A b B ε cars i j x v (a i) hb hbB hsafe hj hij
          (hchoice i hi)⟩ (xr, vr, ar) hrun
  have hordered : ∀ i ∈ cars, ∀ j ∈ cars, i ≠ j →
      i.IsBehind j b B xr vr ∨ j.IsBehind i b B xr vr := by
    intro i hi j hj hneq
    rcases lt_or_gt_of_ne (hsafe.2.1 i hi j hj hneq) with hij | hji
    · exact Or.inl (hpairs i hi j hj hij)
    · exact Or.inr (hpairs j hj i hi hji)
  apply And.intro (fun i hi =>
    (dyn_nonnegative active ε x v a).le_wp trivial (xr, vr, ar) hrun i (hsub hi))
  apply And.intro
  · intro i hi j hj hneq
    rcases hordered i hi j hj hneq with hij | hji
    · exact ne_of_lt (hij.2 hneq).1
    · exact ne_of_gt (hji.2 hneq.symm).1
  · intro i hi j hj hleader
    have hneq : i ≠ j := by grind
    rcases hordered i hi j hj hneq with hij | hji
    · exact hij
    · have hji' := (hji.2 hneq.symm).1
      grind

/-! ## The programs -/

/-- Contract for the leader's nondeterministic acceleration assignment. -/
def l_ctrl' (A B : ℝ) (l : Car) (a : Car → ℝ) : SetM (Car → ℝ)
    requires True
    ensures a_res => -B ≤ a_res l ∧ a_res l ≤ A ∧
      ∀ i, i ≠ l → a_res i = a i
    := do
  let al ← choose ℝ
  unless (-B ≤ al ∧ al ≤ A) do abort
  return Function.update a l al

/-- The three follower choices, with their exact acceleration and frame contract. -/
def f_ctrl' (A b B ε : ℝ) (f l : Car) (x v a : Car → ℝ) : SetM (Car → ℝ)
    requires True
    ensures a_res => FollowerChoice A b B ε f l x v (a_res f) ∧
      ∀ i, i ≠ f → a_res i = a i
    :=
  (do
    let af ← choose ℝ
    unless (-B ≤ af ∧ af ≤ -b) do abort
    return Function.update a f af)
    <|>
  (do
    unless Safe_ε A b B ε x v f l do abort
    let af ← choose ℝ
    unless (-B ≤ af ∧ af ≤ A) do abort
    return Function.update a f af)
    <|>
  (do
    unless v f = 0 do abort
    return Function.update a f 0)

def dyn_llc (_A _b _B ε : ℝ) (f l : Car) (x v a : Car → ℝ) :=
  dyn ε {f, l} x v a

@[spec] theorem dyn_llc_spec (A b B ε : ℝ) (f l : Car) (x v a : Car → ℝ) :
    ⦃(0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧ f.IsBehind l b B x v ∧
      -B ≤ a l ∧ FollowerChoice A b B ε f l x v (a f)⦄
    dyn_llc A b B ε f l x v a
    ⦃fun (x_res, v_res, _) => f.IsBehind l b B x_res v_res⦄ := by
  exact dyn_local_spec {f, l} A b B ε f l (by simp) (by simp) x v a

def llc' (A b B ε : ℝ) (f l : Car) (x v a : Car → ℝ) : SetM LaneResult
    requires (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧ f.IsBehind l b B x v
    ensures res => f.IsBehind l b B res.x res.v
    := do
  let mut (x, v, a) := (x, v, a)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff =>
        (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧ f.IsBehind l b B x v do
    a ← l_ctrl' A B l a
    a ← f_ctrl' A b B ε f l x v a
    (x, v, a) ← dyn_llc A b B ε f l x v a
  return { x, v }

theorem llc_eq (A b B ε : ℝ) (f l : Car) (x v a : Car → ℝ) :
    llc A b B ε f l x v a = llc' A b B ε f l x v a := rfl

/-- FM11 Proposition 1, using the local invariant from Appendix A.1. -/
theorem llc_safe :
    ∀ A b B ε f l x v a,
      (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ ε > 0) → f.IsBehind l b B x v →
        ∀ res ∈ SetM.run (llc A b B ε f l x v a),
          f.IsBehind l b B res.x res.v := by
  intro A b B ε f l x v a hp hbehind res hrun
  rw [llc_eq] at hrun
  exact (llc'.spec A b B ε f l x v a).le_wp ⟨hp, hbehind⟩ res hrun

def leaders' (cars : Finset Car) (x : Car → ℝ) (i : Car) : SetM Car
    requires i ∈ cars
    ensures k => k ∈ cars ∧ x i ≤ x k
    := do
  let mut k := i
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => k ∈ cars ∧ x i ≤ x k do
    let l ← chooseFrom {l | l.IsLeaderOf k cars x}
    k := l
  return k
where finally
  | spec => all_goals simp_all [SetM.run]; all_goals grind

theorem laneSafe_star (cars : Finset Car) (b B : ℝ) (hb : 0 < b) (hbB : b ≤ B)
    (x v : Car → ℝ) (hsafe : LaneSafe cars b B x v) :
    ∀ i ∈ cars, i.IsBehindLStar cars b B x v := by
  intro i hi k hk
  have hpath := (leaders'.spec cars x i).le_wp hi k hk
  exact laneSafe_pairwise cars b B hb hbB x v hsafe i hi k hpath.1 hpath.2

def ctrl_i' (A b B ε : ℝ) (cars : Finset Car) (i : Car)
    (x v a : Car → ℝ) : SetM (Car → ℝ)
    requires True
    ensures a_res => CarChoice A b B ε cars i x v (a_res i)
    :=
  (do
    let ai ← choose ℝ
    unless (-B ≤ ai ∧ ai ≤ -b) do abort
    return Function.update a i ai)
    <|>
  (do
    let l ← chooseFrom {l | l.IsLeaderOf i cars x}
    unless Safe_ε A b B ε x v i l do abort
    let ai ← choose ℝ
    unless (-B ≤ ai ∧ ai ≤ A) do abort
    return Function.update a i ai)
    <|>
  (do
    unless v i = 0 do abort
    return Function.update a i 0)
where finally
  | spec =>
    rename_i hl hsafe hai
    simp only [Function.update_self]
    exact Or.inr (Or.inl ⟨l, hl.2.1, hl, hsafe, hai⟩)

theorem ctrl_i_eq (A b B ε : ℝ) (cars : Finset Car) (i : Car) (x v a : Car → ℝ) :
    ctrl_i A b B ε cars i x v a = ctrl_i' A b B ε cars i x v a := rfl

def ctrl_n' (A b B ε : ℝ) (cars : Finset Car) (x v a : Car → ℝ) : SetM (Car → ℝ)
    requires True
    ensures a_res => ∀ i ∈ cars, CarChoice A b B ε cars i x v (a_res i)
    := do
  let mut a_res := a
  for i in cars.toList
      invariant pref _suff => ∀ j ∈ pref, CarChoice A b B ε cars j x v (a_res j) do
    let ai ← ctrl_i' A b B ε cars i x v a
    a_res := Function.update a_res i (ai i)
  return a_res
where finally
  | spec => all_goals simp_all

def dyn_glc (_A _b _B ε : ℝ) (cars : Finset Car) (x v a : Car → ℝ) := dyn ε cars x v a

@[spec] theorem dyn_glc_spec (A b B ε : ℝ) (cars : Finset Car) (x v a : Car → ℝ) :
    ⦃(0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧ LaneSafe cars b B x v ∧
      (∀ i ∈ cars, CarChoice A b B ε cars i x v (a i))⦄
    dyn_glc A b B ε cars x v a
    ⦃fun (x_res, v_res, _) => LaneSafe cars b B x_res v_res⦄ :=
  dyn_laneSafe cars cars (fun _ hi => hi) A b B ε x v a

def glc' (A b B ε : ℝ) (cars : Finset Car) (x v a : Car → ℝ) : SetM LaneResult
    requires (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧ LaneSafe cars b B x v
    ensures res => LaneSafe cars b B res.x res.v
    := do
  let mut (x, v, a) := (x, v, a)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff =>
        (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧ LaneSafe cars b B x v do
    a ← ctrl_n' A b B ε cars x v a
    (x, v, a) ← dyn_glc A b B ε cars x v a
  return { x, v }

theorem glc_eq (A b B ε : ℝ) (cars : Finset Car) (x v a : Car → ℝ) :
    glc A b B ε cars x v a = glc' A b B ε cars x v a := rfl

/-- FM11 Proposition 2: local safety lifts through the finite leader chain. -/
theorem glc_safe :
    ∀ A b B ε x v a (cars : Finset Car),
      (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ ε > 0) → LaneSafe cars b B x v →
        ∀ res ∈ SetM.run (glc A b B ε cars x v a),
          LaneSafe cars b B res.x res.v ∧
            (∀ i ∈ cars, i.IsBehindLStar cars b B res.x res.v) := by
  intro A b B ε x v a cars hp hsafe res hrun
  rw [glc_eq] at hrun
  have hfinal := (glc'.spec A b B ε cars x v a).le_wp ⟨hp, hsafe⟩ res hrun
  exact ⟨hfinal, laneSafe_star cars b B hp.2.1 hp.2.2.1 res.x res.v hfinal⟩

def lhc' (A b B ε : ℝ) (cars : Finset Car) (x v a : Car → ℝ) :
    SetM LhcResult
    requires (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧ LaneSafe cars b B x v
    ensures res => LaneSafe res.cars b B res.x res.v
    := do
  let mut (x, v, a) := (x, v, a)
  let mut cars := cars
  let i ← choose ℕ
  for _ in [:i]
      invariant _pref _suff =>
        (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧ LaneSafe cars b B x v do
    let j ← choose ℕ
    for _ in [:j]
        invariant _pref _suff =>
          (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧ LaneSafe cars b B x v do
      cars ← delete' cars b B x v
    let j' ← choose ℕ
    for _ in [:j']
        invariant _pref _suff =>
          (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧ LaneSafe cars b B x v do
      cars ← create' cars b B x v
    a ← ctrl_n' A b B ε cars x v a
    (x, v, a) ← dyn_glc A b B ε cars x v a
  return { cars, x, v }

theorem lhc_eq (A b B ε : ℝ) (cars : Finset Car) (x v a : Car → ℝ) :
    lhc A b B ε cars x v a = lhc' A b B ε cars x v a := rfl

/-- FM11 Proposition 3, including the current population after creation and deletion. -/
theorem lhc_safe :
    ∀ A b B ε x v a (cars : Finset Car),
      (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ ε > 0) → LaneSafe cars b B x v →
        ∀ res ∈ SetM.run (lhc A b B ε cars x v a),
          LaneSafe res.cars b B res.x res.v ∧
            (∀ i ∈ res.cars, i.IsBehindLStar res.cars b B res.x res.v) := by
  intro A b B ε x v a cars hp hsafe res hrun
  rw [lhc_eq] at hrun
  have hfinal := (lhc'.spec A b B ε cars x v a).le_wp ⟨hp, hsafe⟩ res hrun
  exact ⟨hfinal, laneSafe_star res.cars b B hp.2.1 hp.2.2.1 res.x res.v hfinal⟩

theorem ctrl_i_choice (A b B ε : ℝ) (cars : Finset Car) (i : Car)
    (x v a : Car → ℝ) (ai : ℝ)
    (hrun : Function.update a i ai ∈ SetM.run (ctrl_i A b B ε cars i x v a)) :
    CarChoice A b B ε cars i x v ai := by
  rw [ctrl_i_eq] at hrun
  simpa using (ctrl_i'.spec A b B ε cars i x v a).le_wp trivial _ hrun

def ctrl_n_l' (A b B ε : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car)
    (x v a : Car → ℝ) : SetM (Car → ℝ)
    requires True
    ensures a_res => ∀ i ∈ lanes.biUnion cars, ∀ l ∈ lanes,
      i ∈ cars l → CarChoice A b B ε (cars l) i x v (a_res i)
    := do
  let mut a_res := a
  for i in (lanes.biUnion cars).toList
      invariant pref _suff => ∀ i ∈ pref, ∀ l ∈ lanes,
        i ∈ cars l → CarChoice A b B ε (cars l) i x v (a_res i) do
    let ai ← choose ℝ
    for l in lanes.toList
        invariant pref _suff => ∀ l ∈ pref,
          i ∈ cars l → CarChoice A b B ε (cars l) i x v ai do
      if i ∈ cars l then
        let a_new := Function.update a i ai
        ensure (a_new ∈ SetM.run (ctrl_i A b B ε (cars l) i x v a))
    a_res := Function.update a_res i ai
  return a_res
where finally
  | spec =>
    all_goals simp_all
    all_goals try
      have hchoice := ctrl_i_choice A b B ε (cars l) i x v a ai
        ‹Function.update a i ai ∈ SetM.run (ctrl_i A b B ε (cars l) i x v a)›
    all_goals grind [Function.update_apply]

def dyn_ghc (_A _b _B ε : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car)
    (x v a : Car → ℝ) := dyn ε (lanes.biUnion cars) x v a

@[spec] theorem dyn_ghc_spec (A b B ε : ℝ) (lanes : Finset Lane)
    (cars : Lane → Finset Car) (x v a : Car → ℝ) :
    ⦃(0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧
      (∀ l ∈ lanes, LaneSafe (cars l) b B x v) ∧
      (∀ i ∈ lanes.biUnion cars, ∀ l ∈ lanes,
        i ∈ cars l → CarChoice A b B ε (cars l) i x v (a i))⦄
    dyn_ghc A b B ε lanes cars x v a
    ⦃fun (x_res, v_res, _) => ∀ l ∈ lanes, LaneSafe (cars l) b B x_res v_res⦄ := by
  apply Triple.iff.mpr
  rintro ⟨hp, hsafe, hchoice⟩ ⟨xr, vr, ar⟩ hrun l hl
  have hsub : cars l ⊆ lanes.biUnion cars := fun _ hi => Finset.mem_biUnion.mpr ⟨l, hl, hi⟩
  exact (dyn_laneSafe _ (cars l) hsub A b B ε x v a).le_wp
    ⟨hp, hsafe l hl, fun i hi => hchoice i (hsub hi) l hl hi⟩ (xr, vr, ar) hrun

def ghc' (A b B ε : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car)
    (x v a : Car → ℝ) : SetM GhcResult
    requires (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧
      ∀ l ∈ lanes, LaneSafe (cars l) b B x v
    ensures res => ∀ l ∈ lanes, LaneSafe (res.cars l) b B res.x res.v
    := do
  let mut (x, v, a) := (x, v, a)
  let mut cars := cars
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ 0 < ε) ∧
        ∀ l ∈ lanes, LaneSafe (cars l) b B x v do
    cars ← delete_l' lanes cars b B x v
    cars ← create_l' lanes cars b B x v
    a ← ctrl_n_l' A b B ε lanes cars x v a
    (x, v, a) ← dyn_ghc A b B ε lanes cars x v a
  return { cars, x, v }

theorem ghc_eq (A b B ε : ℝ) (lanes : Finset Lane) (cars : Lane → Finset Car)
    (x v a : Car → ℝ) : ghc A b B ε lanes cars x v a = ghc' A b B ε lanes cars x v a := rfl

/-- FM11 Theorem 1: lane-wise safety under population changes and shared dynamics. -/
theorem ghc_safe :
    ∀ A b B ε x v a (lanes : Finset Lane) (cars : Lane → Finset Car),
      (0 ≤ A ∧ 0 < b ∧ b ≤ B ∧ ε > 0) →
      (∀ l ∈ lanes, LaneSafe (cars l) b B x v) →
        ∀ res ∈ SetM.run (ghc A b B ε lanes cars x v a),
          ∀ l ∈ lanes, LaneSafe (res.cars l) b B res.x res.v ∧
            (∀ i ∈ res.cars l, i.IsBehindLStar (res.cars l) b B res.x res.v) := by
  intro A b B ε x v a lanes cars hp hsafe res hrun
  rw [ghc_eq] at hrun
  have hfinal := (ghc'.spec A b B ε lanes cars x v a).le_wp ⟨hp, hsafe⟩ res hrun
  intro l hl
  exact ⟨hfinal l hl, laneSafe_star (res.cars l) b B hp.2.1 hp.2.2.1 res.x res.v (hfinal l hl)⟩

end FM11.Direct
