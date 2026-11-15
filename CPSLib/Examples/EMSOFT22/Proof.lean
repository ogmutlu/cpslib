import CPSLib.Examples.EMSOFT22.Model
import CPSLib.Tactic.OdeDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Safety proofs for the EMSOFT22 train controllers

This file imports only the shared model and proves the five challenge statements
independently. The conservative proof follows the braking-margin invariant in
`IV_I_conservative.kyx`. The air-brake proof differentiates the archived stopping
distance in both buildup branches, including their common boundary, and treats
saturated braking separately. Finite-loop invariants compose those analytic steps.

The literal signed differential quantifiers imply zero track-change bounds and
constant slope and curve maps. These consequences simplify the refined estimates;
the proofs still establish safety of the continuous evolutions. The Taylor proof
uses a scalar comparison argument and decreasing Davis resistance. The freight
corollary specializes the resulting abstract Taylor theorem.
-/

open CPSLib

namespace EMSOFT22

open Std.WP
open scoped Topology
set_option experimental.vcgen true
set_option experimental.intrinsic true

noncomputable section

/--
Common constant and track-map assumptions, Eq. (6) and `conditionsOnConsts`.
Smoothness makes dL's interpretation of uninterpreted function symbols explicit.
-/
@[reducible]
def Bounds (params : Parameters) (track : Track) : Prop :=
  0 < params.amax ∧ 0 < params.bmax ∧ params.a1 < 0 ∧ params.a2 < 0 ∧
    0 ≤ params.ms ∧ 0 < params.T ∧ 0 < params.bmax - params.ms ∧
    params.abmax < 0 ∧ params.mp < 0 ∧
    (∀ p, |track.slope p| ≤ params.ms) ∧ (∀ p, track.curve p ≤ 0) ∧ track.Smooth

/--
The artifact's `limitedTrackChange`, preserving both unrestricted real quantifiers.
For a smooth unary map, the differential term `(slope(x))'` evaluates to
`deriv slope x * x'`, and likewise for curvature. No sign restriction is added
to `x'`, and the right-hand side retains signed `x'` rather than its absolute value.
-/
@[reducible]
def LimitedTrackChange (params : Parameters) (track : Track) : Prop :=
  (∀ x' x : ℝ, |deriv track.slope x * x'| ≤ params.hmax * x') ∧
    (∀ x' x : ℝ, |deriv track.curve x * x'| ≤ params.ccft * x')

/--
Track-aware assumptions of `conditionsOnConsts` and `limitedTrackChange` in the
slope, air-brake, and Taylor artifacts. The signed differential-symbol quantifiers
are preserved through `LimitedTrackChange`, without replacing the artifact's premise.
-/
@[reducible]
def TrackBounds (params : Parameters) (track : Track) : Prop :=
  Bounds params track ∧ 0 < params.amax - params.ms ∧
    0 < params.amax - params.ms + params.mc ∧
    0 ≤ params.hmax ∧ params.mc ≤ 0 ∧ 0 ≤ params.ccft ∧
    (∀ p, params.mc ≤ track.curve p) ∧ LimitedTrackChange params track

/-- Initial nonnegative speed, released air brakes, and strict immediate braking margin. -/
@[reducible]
def Initial (brakeDist : ℝ → ℝ) (e : ℝ) (train : Train) : Prop :=
  0 ≤ train.v ∧ train.ab = 0 ∧ train.mb = 0 ∧ brakeDist train.v < e - train.p

/-- The safety postcondition in all five paper claims. -/
@[reducible]
def WithinAuthority (e : ℝ) (train : Train) : Prop := 0 < e - train.p

namespace Braking

private theorem ramp_facts (params : Parameters) (v ab : ℝ)
    (hb : 0 < params.bmax - params.ms) (hm : params.mp < 0)
    (hv : 0 ≤ v) (ha : ab ≤ 0) :
    0 ≤ rampStoppingTime params v ab ∧
      v - (params.bmax - params.ms - ab) * rampStoppingTime params v ab +
        params.mp / 2 * rampStoppingTime params v ab ^ 2 = 0 ∧
      0 < params.bmax - params.ms - ab - params.mp * rampStoppingTime params v ab := by
  set b := params.bmax - params.ms - ab
  have hb' : 0 < b := by dsimp [b]; linarith
  have hd : 0 < b ^ 2 - 2 * params.mp * v := by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hm.le hv]
  have hs := Real.sq_sqrt hd.le
  have hz := Real.sqrt_nonneg (b ^ 2 - 2 * params.mp * v)
  have hbz : b ≤ Real.sqrt (b ^ 2 - 2 * params.mp * v) := by nlinarith
  have hr : params.mp * rampStoppingTime params v ab =
      b - Real.sqrt (b ^ 2 - 2 * params.mp * v) := by
    simp [rampStoppingTime, b, abs_of_nonneg hz, hm.ne, mul_div_cancel₀]
  have hr0 : 0 ≤ rampStoppingTime params v ab := by nlinarith
  refine ⟨hr0, ?_, ?_⟩
  · nlinarith [sq_nonneg (params.mp * rampStoppingTime params v ab - b)]
  · nlinarith

private def airFormula (params : Parameters) (v ab t : ℝ) : ℝ :=
  let b := params.bmax - params.ms - ab
  let vf := v - b * t + params.mp / 2 * t ^ 2
  v * t - b / 2 * t ^ 2 + params.mp / 6 * t ^ 3 +
    vf ^ 2 / (2 * (params.bmax - params.ms - params.abmax))

private theorem airFormula_deriv (params : Parameters)
    {v ab τ : ℝ → ℝ} {v' ab' τ' x : ℝ} {s : Set ℝ}
    (hv : HasDerivWithinAt v v' s x) (ha : HasDerivWithinAt ab ab' s x)
    (ht : HasDerivWithinAt τ τ' s x) :
    let B := params.bmax - params.ms - params.abmax
    let b := params.bmax - params.ms - ab x
    let vf := v x - b * τ x + params.mp / 2 * τ x ^ 2
    HasDerivWithinAt (fun y => airFormula params (v y) (ab y) (τ y))
      ((τ x + vf / B) * v' + (τ x ^ 2 / 2 + vf * τ x / B) * ab' +
        vf * (1 + (-b + params.mp * τ x) / B) * τ') s x := by
  have hb := (hasDerivWithinAt_const x s (params.bmax - params.ms)).sub ha
  have hvf := (hv.sub (hb.mul ht)).add ((ht.pow 2).const_mul (params.mp / 2))
  have hd := (((hv.mul ht).sub ((hb.div_const 2).mul (ht.pow 2))).add
    ((ht.pow 3).const_mul (params.mp / 6))).add
    ((hvf.pow 2).div_const (2 * (params.bmax - params.ms - params.abmax)))
  convert hd using 1
  · rfl
  · dsimp
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

private theorem min_comp_deriv {r q : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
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

private theorem air_deriv (params : Parameters)
    {v ab : ℝ → ℝ} {v' ab' x : ℝ} {s : Set ℝ}
    (hv : HasDerivWithinAt v v' s x) (ha : HasDerivWithinAt ab ab' s x)
    (hb : 0 < params.bmax - params.ms) (hm : params.mp < 0)
    (hmax : params.abmax < 0) (hv₀ : 0 ≤ v x) (ha₀ : ab x ≤ 0) :
    let t := buildupTime params (v x) (ab x)
    let B := params.bmax - params.ms - params.abmax
    let vf := v x - (params.bmax - params.ms - ab x) * t + params.mp / 2 * t ^ 2
    HasDerivWithinAt (fun y => brakeDistAir params (v y) (ab y))
      ((t + vf / B) * v' + (t ^ 2 / 2 + vf * t / B) * ab') s x := by
  have hB : params.bmax - params.ms - params.abmax ≠ 0 := by linarith
  have hd : 0 < (params.bmax - params.ms - ab x) ^ 2 - 2 * params.mp * v x := by
    have hb' : 0 < params.bmax - params.ms - ab x := by linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hm.le hv₀]
  have hbder := (hasDerivWithinAt_const x s (params.bmax - params.ms)).sub ha
  have hsqrt := ((hbder.pow 2).sub (hv.const_mul (2 * params.mp))).sqrt hd.ne'
  have hr := (hbder.sub hsqrt).div_const params.mp
  change HasDerivWithinAt
    (fun y => (params.bmax - params.ms - ab y -
      Real.sqrt ((params.bmax - params.ms - ab y) ^ 2 - 2 * params.mp * v y)) /
        params.mp) _ s x at hr
  have hrfun : (fun y => rampStoppingTime params (v y) (ab y)) =
      (fun y => (params.bmax - params.ms - ab y -
        Real.sqrt ((params.bmax - params.ms - ab y) ^ 2 - 2 * params.mp * v y)) /
          params.mp) := by
    funext y
    simp only [rampStoppingTime, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← hrfun] at hr
  have ht := ((hasDerivWithinAt_const x s params.abmax).sub ha).div_const params.mp
  change HasDerivWithinAt (fun y => saturationTime params (ab y)) _ s x at ht
  change HasDerivWithinAt
    (fun y => airFormula params (v y) (ab y)
      (min (saturationTime params (ab y)) (rampStoppingTime params (v y) (ab y)))) _ s x
  apply min_comp_deriv ht.continuousWithinAt hr.continuousWithinAt
  · intro hle
    simp only [buildupTime, min_eq_left hle]
    apply (airFormula_deriv params hv ha ht).congr_deriv
    have hsat : params.mp * saturationTime params (ab x) = params.abmax - ab x := by
      simp [saturationTime, hm.ne, mul_div_cancel₀]
    have hcancel : 1 + (-(params.bmax - params.ms - ab x) +
        params.mp * saturationTime params (ab x)) /
          (params.bmax - params.ms - params.abmax) = 0 := by
      rw [hsat]
      field_simp
      ring
    rw [hcancel]
    ring
  · intro hle
    simp only [buildupTime, min_eq_right hle]
    apply (airFormula_deriv params hv ha hr).congr_deriv
    have hvf := (ramp_facts params (v x) (ab x) hb hm hv₀ ha₀).2.1
    rw [hvf]
    ring

private def speedGradient (params : Parameters) (v ab : ℝ) : ℝ :=
  let t := buildupTime params v ab
  let vf := v - (params.bmax - params.ms - ab) * t + params.mp / 2 * t ^ 2
  t + vf / (params.bmax - params.ms - params.abmax)

private def airGradient (params : Parameters) (v ab : ℝ) : ℝ :=
  let t := buildupTime params v ab
  let vf := v - (params.bmax - params.ms - ab) * t + params.mp / 2 * t ^ 2
  t ^ 2 / 2 + vf * t / (params.bmax - params.ms - params.abmax)

private theorem air_facts (params : Parameters) (v ab : ℝ)
    (hb : 0 < params.bmax - params.ms) (hm : params.mp < 0) (hmax : params.abmax < 0)
    (hv : 0 ≤ v) (ha : ab ≤ 0) (hasat : params.abmax ≤ ab) :
    0 ≤ brakeDistAir params v ab ∧ 0 ≤ speedGradient params v ab ∧
      speedGradient params v ab * (-(params.bmax - params.ms - ab)) +
        airGradient params v ab * params.mp = -v := by
  obtain ⟨hr₀, hre, _⟩ := ramp_facts params v ab hb hm hv ha
  have hsat : params.mp * saturationTime params ab = params.abmax - ab := by
    simp [saturationTime, hm.ne, mul_div_cancel₀]
  have hs₀ : 0 ≤ saturationTime params ab := by nlinarith
  let t := buildupTime params v ab
  let b := params.bmax - params.ms - ab
  let B := params.bmax - params.ms - params.abmax
  let vf := v - b * t + params.mp / 2 * t ^ 2
  have ht₀ : 0 ≤ t := le_min hs₀ hr₀
  have htr : t ≤ rampStoppingTime params v ab := min_le_right _ _
  have hb₀ : 0 < b := by dsimp [b]; linarith
  have hB₀ : 0 < B := by dsimp [B]; linarith
  have hvf : 0 ≤ vf := by
    have hdiff : 0 ≤ rampStoppingTime params v ab - t := by linarith
    have hfactor : 0 ≤ b - params.mp / 2 * (rampStoppingTime params v ab + t) := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hm.le (add_nonneg hr₀ ht₀)]
    have heq : vf = (rampStoppingTime params v ab - t) *
        (b - params.mp / 2 * (rampStoppingTime params v ab + t)) := by
      dsimp [vf]
      nlinarith [hre]
    rw [heq]
    exact mul_nonneg hdiff hfactor
  have hnonneg : 0 ≤ brakeDistAir params v ab := by
    change 0 ≤ v * t - b / 2 * t ^ 2 + params.mp / 6 * t ^ 3 + vf ^ 2 / (2 * B)
    calc
      0 ≤ vf * t + b / 2 * t ^ 2 + (-params.mp) / 3 * t ^ 3 + vf ^ 2 / (2 * B) := by
        exact add_nonneg (add_nonneg
          (add_nonneg (mul_nonneg hvf ht₀)
            (mul_nonneg (div_nonneg hb₀.le (by norm_num)) (sq_nonneg t)))
          (mul_nonneg (div_nonneg (by linarith) (by norm_num)) (pow_nonneg ht₀ 3)))
          (div_nonneg (sq_nonneg vf) (by linarith))
      _ = _ := by dsimp [vf]; ring
  have hgrad : 0 ≤ speedGradient params v ab := by
    change 0 ≤ t + vf / B
    positivity
  have hcancel : vf * (1 + (-b + params.mp * t) / B) = 0 := by
    by_cases h : saturationTime params ab ≤ rampStoppingTime params v ab
    · have ht : t = saturationTime params ab := min_eq_left h
      have heq : 1 + (-b + params.mp * t) / B = 0 := by
        rw [ht, hsat]
        dsimp [b, B]
        field_simp [show params.bmax - params.ms - params.abmax ≠ 0 from hB₀.ne']
        ring
      rw [heq, mul_zero]
    · have ht : t = rampStoppingTime params v ab := min_eq_right (le_of_not_ge h)
      have heq : vf = 0 := by dsimp [vf]; rw [ht]; exact hre
      rw [heq, zero_mul]
  refine ⟨hnonneg, hgrad, ?_⟩
  have hid : speedGradient params v ab * (-b) + airGradient params v ab * params.mp + v =
      vf * (1 + (-b + params.mp * t) / B) := by
    dsimp only [speedGradient, airGradient]
    change (t + vf / B) * (-b) + (t ^ 2 / 2 + vf * t / B) * params.mp + v = _
    dsimp [vf]
    ring
  linarith

private theorem air_saturated (params : Parameters) (v : ℝ)
    (hb : 0 < params.bmax - params.ms) (hm : params.mp < 0)
    (hmax : params.abmax < 0) (hv : 0 ≤ v) :
    brakeDistAir params v params.abmax =
      v ^ 2 / (2 * (params.bmax - params.ms - params.abmax)) := by
  have hr := (ramp_facts params v params.abmax hb hm hv hmax.le).1
  simp [brakeDistAir, buildupTime, saturationTime, min_eq_left hr]

private theorem air_mono (params : Parameters)
    (hb : 0 < params.bmax - params.ms) (hm : params.mp < 0) (hmax : params.abmax < 0) :
    MonotoneOn (fun v => brakeDistAir params v 0) (Set.Ici 0) := by
  have hder : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt
      (fun v => brakeDistAir params v 0) (speedGradient params x 0) (Set.Ici 0) x := by
    intro x hx
    simpa only [speedGradient, mul_one, mul_zero, add_zero, id_eq] using
      air_deriv params (hasDerivWithinAt_id x (Set.Ici 0))
        (hasDerivWithinAt_const x (Set.Ici 0) (0 : ℝ)) hb hm hmax hx le_rfl
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
  · intro x hx; exact (hder x hx).continuousWithinAt
  · intro x hx; exact (hder x (interior_subset hx)).mono interior_subset
  · intro x hx
    exact (air_facts params x 0 hb hm hmax (interior_subset hx) le_rfl hmax.le).2.1

end Braking

private theorem acceleration_base_le (params : Parameters) (track : Track)
    (hB : Bounds params track) (al p v : ℝ) (hv : 0 ≤ v) :
    acceleration params track al p v ≤ al + params.ms := by
  rcases hB with ⟨_, _, h1, h2, _, _, _, _, _, hs, hc, _⟩
  have hs' := (abs_le.mp (hs p)).2
  have hr1 := mul_nonpos_of_nonpos_of_nonneg h1.le hv
  have hr2 := mul_nonpos_of_nonpos_of_nonneg h2.le (sq_nonneg v)
  dsimp [acceleration, resistance]
  linarith [hc p]

private def AirInvariant (params : Parameters) (e : ℝ) (s : Train) : Prop :=
  0 ≤ s.v ∧ s.ab ≤ 0 ∧ brakeDistAir params s.v (max s.ab params.abmax) + s.p - e < 0

private def rampBrakingODE (params : Parameters) (track : Track) : MotionState → MotionState
  | (p, v, ab, _t) => (v, acceleration params track (-params.bmax + ab) p v, params.mp, 1)

private theorem air_ramp_braking (params : Parameters) (track : Track) (e : ℝ)
    (domain : MotionState → Prop) (hB : Bounds params track)
    (hdom : ∀ st, domain st → 0 ≤ st.2.1 ∧ params.abmax ≤ st.2.2.1) :
    Ensures (evolve (rampBrakingODE params track) domain)
      (fun st : MotionState => st.2.2.1 ≤ 0 ∧
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0)
      (fun st : MotionState => 0 ≤ st.2.1 ∧ st.2.2.1 ≤ 0 ∧
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0) := by
  have hb := hB.2.2.2.2.2.2.1
  have hm := hB.2.2.2.2.2.2.2.2.1
  have hmax := hB.2.2.2.2.2.2.2.1
  apply dC (cut := fun st : MotionState => st.2.2.1 ≤ 0)
  · apply dIle (fun st : MotionState => st.2.2.1) (fun _ => params.mp)
    · ode_deriv [rampBrakingODE]
    · intro st hst; exact hst.1
    · intro st _; exact hm.le
  · apply dC (cut := fun st : MotionState =>
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0)
    · apply dIlt
        (fun st : MotionState => brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) +
          st.1 - e)
        (fun st : MotionState => Braking.speedGradient params st.2.1 st.2.2.1 *
          acceleration params track (-params.bmax + st.2.2.1) st.1 st.2.1 +
          Braking.airGradient params st.2.1 st.2.2.1 * params.mp + st.2.1)
      · intro path interval hODE hDomain t ht
        have hp := OdeDeriv.hasDerivWithinAt_fst (hODE t ht)
        have hv := OdeDeriv.hasDerivWithinAt_fst
          (OdeDeriv.hasDerivWithinAt_snd (hODE t ht))
        have ha := OdeDeriv.hasDerivWithinAt_fst
          (OdeDeriv.hasDerivWithinAt_snd (OdeDeriv.hasDerivWithinAt_snd (hODE t ht)))
        have hd := ((Braking.air_deriv params hv ha hb hm hmax
          (hdom _ (hDomain t ht).1).1 (hDomain t ht).2).add hp).sub_const e
        apply hd.congr_of_mem
        · intro u hu
          dsimp only
          rw [max_eq_left (hdom _ (hDomain u hu).1).2]
          rfl
        · exact ht
      · intro st hst; exact hst.2
      · intro st hst
        have hf := Braking.air_facts params st.2.1 st.2.2.1 hb hm hmax
          (hdom st hst.1).1 hst.2 (hdom st hst.1).2
        have ha := acceleration_base_le params track hB (-params.bmax + st.2.2.1)
          st.1 st.2.1 (hdom st hst.1).1
        nlinarith [mul_nonneg hf.2.1 (show 0 ≤
          -(params.bmax - params.ms - st.2.2.1) -
            acceleration params track (-params.bmax + st.2.2.1) st.1 st.2.1 by linarith)]
    · apply dW
      intro st hst
      exact ⟨(hdom st hst.1.1).1, hst.1.2, hst.2⟩

private def saturatedBrakingODE (params : Parameters) (track : Track) : MotionState → MotionState
  | (p, v, _ab, _t) =>
    (v, acceleration params track (-params.bmax + params.abmax) p v, params.mp, 1)

private theorem air_saturated_braking (params : Parameters) (track : Track) (e : ℝ)
    (domain : MotionState → Prop) (hB : Bounds params track)
    (hdom : ∀ st, domain st → 0 ≤ st.2.1 ∧ st.2.2.1 ≤ params.abmax) :
    Ensures (evolve (saturatedBrakingODE params track) domain)
      (fun st : MotionState => st.2.2.1 ≤ 0 ∧
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0)
      (fun st : MotionState => 0 ≤ st.2.1 ∧ st.2.2.1 ≤ 0 ∧
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0) := by
  have hb := hB.2.2.2.2.2.2.1
  have hm := hB.2.2.2.2.2.2.2.2.1
  have hmax := hB.2.2.2.2.2.2.2.1
  have hfull : 0 < params.bmax - params.ms - params.abmax := by linarith
  apply dC (cut := fun st : MotionState =>
    brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0)
  · apply dIlt
      (fun st : MotionState => brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) +
        st.1 - e)
      (fun st : MotionState => 2 * st.2.1 *
        acceleration params track (-params.bmax + params.abmax) st.1 st.2.1 /
          (2 * (params.bmax - params.ms - params.abmax)) + st.2.1)
    · intro path interval hODE hDomain t ht
      have hp := OdeDeriv.hasDerivWithinAt_fst (hODE t ht)
      have hv := OdeDeriv.hasDerivWithinAt_fst
        (OdeDeriv.hasDerivWithinAt_snd (hODE t ht))
      have hd := (((hv.pow 2).div_const
        (2 * (params.bmax - params.ms - params.abmax))).add hp).sub_const e
      simp only [saturatedBrakingODE, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
      apply hd.congr_of_mem
      · intro u hu
        dsimp only
        rw [max_eq_right (hdom _ (hDomain u hu)).2,
          Braking.air_saturated params _ hb hm hmax (hdom _ (hDomain u hu)).1]
        rfl
      · exact ht
    · intro st hst; exact hst.2
    · intro st hst
      have hv := (hdom st hst).1
      have ha := acceleration_base_le params track hB (-params.bmax + params.abmax)
        st.1 st.2.1 hv
      have hdiv := (div_le_iff₀
        (show 0 < 2 * (params.bmax - params.ms - params.abmax) by positivity)).mpr
        (show 2 * st.2.1 *
          acceleration params track (-params.bmax + params.abmax) st.1 st.2.1 ≤
            (-st.2.1) * (2 * (params.bmax - params.ms - params.abmax)) by
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hv (show
            acceleration params track (-params.bmax + params.abmax) st.1 st.2.1 +
              (params.bmax - params.ms - params.abmax) ≤ 0 by linarith)])
      linarith
  · apply dW
    intro st hst
    exact ⟨(hdom st hst.1).1, ((hdom st hst.1).2).trans hmax.le, hst.2⟩

private theorem tangent_bound {f f' : ℝ → ℝ} {duration v₀ q t₀ : ℝ}
    (hd : 0 ≤ duration) (hq : 0 ≤ q) (ht : 0 ≤ t₀)
    (hder : ∀ t ∈ Set.Icc 0 duration, HasDerivWithinAt f (f' t) (Set.Icc 0 duration) t)
    (hinit : f 0 ≤ v₀ + q * t₀)
    (hbound : ∀ t ∈ Set.Icc 0 duration, v₀ ≤ f t → f' t ≤ q) :
    f duration ≤ v₀ + q * (t₀ + duration) := by
  by_contra hfail
  have hgap : 0 < f duration - (v₀ + q * (t₀ + duration)) := by linarith
  let δ := (f duration - (v₀ + q * (t₀ + duration))) / (2 * (1 + duration))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hright : ∀ t ∈ Set.Ico 0 duration, HasDerivWithinAt f (f' t) (Set.Ici t) t := by
    intro t ht'
    apply (hder t ⟨ht'.1, ht'.2.le⟩).mono_of_mem_nhdsWithin
    have hle : ∀ᶠ u in 𝓝[Set.Ici t] t, t ≤ u := self_mem_nhdsWithin
    have hlt : ∀ᶠ u in 𝓝[Set.Ici t] t, u < duration :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds ht'.2)
    exact (hle.and hlt).mono fun u hu => ⟨ht'.1.trans hu.1, hu.2.le⟩
  have hB : ∀ t, HasDerivAt (fun u => v₀ + q * (t₀ + u) + δ * (1 + u)) (q + δ) t := by
    intro t
    convert (((hasDerivAt_id t).const_add t₀).const_mul q).const_add v₀ |>.add
      (((hasDerivAt_id t).const_add 1).const_mul δ) using 1 <;>
      first | (funext u; dsimp) | ring
  have hle := image_le_of_deriv_right_lt_deriv_boundary
    (fun t ht' => (hder t ht').continuousWithinAt) hright
    (B := fun u => v₀ + q * (t₀ + u) + δ * (1 + u))
    (by simpa only [add_zero, mul_one] using hinit.trans (by linarith :
      v₀ + q * t₀ ≤ v₀ + q * t₀ + δ)) hB
    (by
      intro t ht' heq
      have hv : v₀ ≤ f t := by
        rw [heq]
        nlinarith [mul_nonneg hq (add_nonneg ht ht'.1),
          mul_nonneg hδ.le (show 0 ≤ 1 + t by linarith [ht'.1])]
      have hq' := hbound t ⟨ht'.1, ht'.2.le⟩ hv
      linarith) (show duration ∈ Set.Icc (0 : ℝ) duration from ⟨hd, le_rfl⟩)
  have hδeq : δ * (1 + duration) =
      (f duration - (v₀ + q * (t₀ + duration))) / 2 := by
    dsimp [δ]
    field_simp
  linarith

private theorem evolve_speed_bound (ode : MotionState → MotionState)
    (domain : MotionState → Prop) (v₀ q : ℝ) (hq : 0 ≤ q)
    (hclock : ∀ st, (ode st).2.2.2 = 1)
    (hbound : ∀ st, domain st → v₀ ≤ st.2.1 → (ode st).2.1 ≤ q) :
    Ensures (evolve ode domain)
      (fun st : MotionState => 0 ≤ st.2.2.2 ∧ st.2.1 ≤ v₀ + q * st.2.2.2)
      (fun st : MotionState => st.2.1 ≤ v₀ + q * st.2.2.2) := by
  intro initial hinit
  refine Triple.iff.mp (evolveSemantic_spec (Q := fun st : MotionState =>
    st.2.1 ≤ v₀ + q * st.2.2.2) (Evolvable.denotation ode) domain initial) ?_
  intro duration hd path hevol
  have hv : ∀ t ∈ Set.Icc (0 : ℝ) duration,
      HasDerivWithinAt (fun t => (path t).2.1) (ode (path t)).2.1
        (Set.Icc 0 duration) t := by
    intro t ht
    exact OdeDeriv.hasDerivWithinAt_fst (OdeDeriv.hasDerivWithinAt_snd (hevol.2.2 t ht))
  have ht : ∀ t ∈ Set.Icc (0 : ℝ) duration,
      HasDerivWithinAt (fun t => (path t).2.2.2 - t) 0 (Set.Icc 0 duration) t := by
    intro t ht
    have h := OdeDeriv.hasDerivWithinAt_snd
      (OdeDeriv.hasDerivWithinAt_snd (OdeDeriv.hasDerivWithinAt_snd (hevol.2.2 t ht)))
    have hsub := h.sub (hasDerivWithinAt_id t (Set.Icc 0 duration))
    simp only [hclock, sub_self] at hsub
    exact hsub.congr (fun _ _ => rfl) rfl
  have htime := SemanticODE.preservedByDerivative_eq duration hd
    (fun t => (path t).2.2.2 - t) (fun _ => 0) ht (fun _ _ => rfl)
  have hvel := tangent_bound hd hq hinit.1 hv
    (by simpa only [hevol.1] using hinit.2)
    (fun t ht hle => hbound (path t) (hevol.2.1 t ht) hle)
  rw [hevol.1] at htime
  simp only [sub_zero] at htime
  nlinarith

private def FreeBounds (c q p₀ v₀ : ℝ) (st : MotionState) : Prop :=
  st.2.2.1 = 0 ∧ 0 ≤ st.2.2.2 ∧ st.2.1 ≤ v₀ + q * st.2.2.2 ∧
    st.1 ≤ p₀ + v₀ * st.2.2.2 + c / 2 * st.2.2.2 ^ 2

private theorem free_mode_bounds (params : Parameters) (track : Track)
    (al c q p₀ v₀ : ℝ) (mode : AirBrakeMode) (hmax : params.abmax < 0)
    (hq : 0 ≤ q) (hqc : q ≤ c)
    (hbound : ∀ p v, v₀ ≤ v → acceleration params track al p v ≤ q) :
    Ensures (evolve (modeODE params track al 0 mode) (modeDomain params mode))
      (FreeBounds c q p₀ v₀)
      (fun st : MotionState => FreeBounds c q p₀ v₀ st ∧
        0 ≤ st.2.1 ∧ st.2.2.2 ≤ params.T) := by
  apply dC (cut := fun st : MotionState => st.2.2.1 = 0)
  · apply dIeq (fun st : MotionState => st.2.2.1) (fun _ => 0)
    · ode_deriv
    · intro st hst; exact hst.1
    · intros; rfl
  · apply dC (cut := fun st : MotionState => 0 ≤ st.2.2.2)
    · apply dIge (fun st : MotionState => st.2.2.2) (fun _ => 1)
      · ode_deriv
      · intro st hst; exact hst.2.1
      · intros; norm_num
    · apply dC (cut := fun st : MotionState => st.2.1 ≤ v₀ + q * st.2.2.2)
      · intro st hst
        apply evolve_speed_bound _ _ v₀ q hq
          (fun _ => rfl) ?_ st ⟨hst.2.1, hst.2.2.1⟩
        intro state hstate hle
        have hab := hstate.1.2
        cases mode with
        | saturated =>
          have hs := hstate.1.1.2
          dsimp [modeDomain] at hs
          linarith
        | saturationFirst =>
          simpa [modeODE, AirBrakeMode.airAcceleration, hab] using hbound state.1 state.2.1 hle
        | stopFirst =>
          simpa [modeODE, AirBrakeMode.airAcceleration, hab] using hbound state.1 state.2.1 hle
      · apply dC (cut := fun st : MotionState =>
          st.1 - p₀ - v₀ * st.2.2.2 - c / 2 * st.2.2.2 ^ 2 ≤ 0)
        · apply dIle
            (fun st : MotionState => st.1 - p₀ - v₀ * st.2.2.2 - c / 2 * st.2.2.2 ^ 2)
            (fun st : MotionState => st.2.1 - v₀ - c * st.2.2.2)
          · ode_deriv
          · intro st hst; have h := hst.2.2.2; linarith
          · intro st hst
            nlinarith [mul_nonneg (sub_nonneg.mpr hqc) hst.1.2]
        · apply dW
          intro st hst
          exact ⟨⟨hst.1.1.1.2, hst.1.1.2, hst.1.2, by linarith [hst.2]⟩,
            hst.1.1.1.1.1.2, hst.1.1.1.1.1.1⟩

private theorem air_mode_braking (params : Parameters) (track : Track) (e : ℝ)
    (mode : AirBrakeMode) (hB : Bounds params track) :
    Ensures (evolve (modeODE params track (-params.bmax) params.mp mode) (modeDomain params mode))
      (fun st : MotionState => st.2.2.1 ≤ 0 ∧
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0)
      (fun st : MotionState => 0 ≤ st.2.1 ∧ st.2.2.1 ≤ 0 ∧
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0) := by
  cases mode with
  | saturated =>
    exact air_saturated_braking params track e _ hB (fun st h => ⟨h.1.2, h.2⟩)
  | saturationFirst =>
    exact air_ramp_braking params track e _ hB (fun st h => ⟨h.1.2, h.2.1⟩)
  | stopFirst =>
    exact air_ramp_braking params track e _ hB (fun st h => ⟨h.1.2, h.2.1⟩)

private theorem split_braking (params : Parameters) (track : Track) (e : ℝ)
    (hB : Bounds params track) (train : Train) (hal : train.al = -params.bmax)
    (hmb : train.mb = params.mp) (hinv : AirInvariant params e train) :
    ∀ res ∈ SetM.run (splitDynamics params track train), AirInvariant params e res := by
  intro res hres
  apply SetM.of_wp_run_mem hres
  unfold splitDynamics
  vcgen (errorOnMissingSpec := false) invariants
  | inv1 => fun _ _ s => s.al = -params.bmax ∧ s.mb = params.mp ∧ AirInvariant params e s
  all_goals try simp_all only [SetM.wp_pure, binderNameHint, true_and, and_true]
  rename_i state hstate
  exact air_mode_braking params track e mode hB _ ⟨hstate.2.2.2.1, hstate.2.2.2.2⟩

private theorem split_free_bounds (params : Parameters) (track : Track)
    (c q : ℝ) (train : Train) (hmax : params.abmax < 0) (hT : 0 ≤ params.T)
    (hq : 0 ≤ q) (hqc : q ≤ c) (hab : train.ab = 0) (hmb : train.mb = 0)
    (ht : train.t = 0) (hv : 0 ≤ train.v)
    (hbound : ∀ p v, train.v ≤ v → acceleration params track train.al p v ≤ q) :
    ∀ res ∈ SetM.run (splitDynamics params track train),
      res.ab = 0 ∧ 0 ≤ res.v ∧ res.v ≤ train.v + q * params.T ∧
        res.p ≤ train.p + train.v * params.T + c / 2 * params.T ^ 2 := by
  intro res hres
  apply SetM.of_wp_run_mem hres
  unfold splitDynamics
  vcgen (errorOnMissingSpec := false) invariants
  | inv1 => fun _ _ s => s.al = train.al ∧ s.mb = 0 ∧
      FreeBounds c q train.p train.v (s.p, s.v, s.ab, s.t) ∧ 0 ≤ s.v ∧ s.t ≤ params.T
  all_goals try simp_all only [SetM.wp_pure, binderNameHint, true_and, and_true]
  · simp [FreeBounds]
  · rename_i state hstate
    obtain ⟨ha, ht₀, hvel, hpos⟩ := hstate.2.2.1
    have hc : 0 ≤ c := hq.trans hqc
    refine ⟨ha, hvel.trans ?_, hpos.trans ?_⟩
    · gcongr; exact hstate.2.2.2.2
    · gcongr <;> exact hstate.2.2.2.2
  · rename_i state hstate
    exact free_mode_bounds params track train.al c q train.p train.v mode hmax hq hqc hbound
      _ hstate.2.2.1

private theorem free_evolve_bounds (params : Parameters) (track : Track)
    (al c p₀ v₀ : ℝ) (habmax : params.abmax ≤ 0)
    (hbound : ∀ p v, 0 ≤ v → acceleration params track al p v ≤ c) :
    Ensures (evolve (motionODE params track al 0) (motionDomain params))
      (fun st : MotionState => st = (p₀, v₀, 0, 0))
      (fun st : MotionState => st.2.2.1 = 0 ∧ 0 ≤ st.2.2.2 ∧ st.2.2.2 ≤ params.T ∧
        0 ≤ st.2.1 ∧ st.2.1 ≤ v₀ + c * st.2.2.2 ∧
        st.1 ≤ p₀ + v₀ * st.2.2.2 + c / 2 * st.2.2.2 ^ 2) := by
  apply dC (cut := fun st : MotionState => st.2.2.1 = 0)
  · apply dIeq (fun st : MotionState => st.2.2.1) (fun _ => 0)
    · ode_deriv
    · intro st hst; subst st; rfl
    · intros; rfl
  · apply dC (cut := fun st : MotionState => 0 ≤ st.2.2.2)
    · apply dIge (fun st : MotionState => st.2.2.2) (fun _ => 1)
      · ode_deriv
      · intro st hst; subst st; exact le_rfl
      · intros; norm_num
    · apply dC (cut := fun st : MotionState => st.2.1 - v₀ - c * st.2.2.2 ≤ 0)
      · apply dIle (fun st : MotionState => st.2.1 - v₀ - c * st.2.2.2)
          (fun st : MotionState => acceleration params track al st.1 st.2.1 - c)
        · ode_deriv [motionDomain, motionODE, acceleration, resistance,
            max_eq_left (show params.abmax ≤ (0 : ℝ) from habmax)]
        · intro st hst; subst st; simp
        · intro st hst
          exact sub_nonpos.mpr (hbound st.1 st.2.1 hst.1.1.2)
      · apply dC (cut := fun st : MotionState =>
            st.1 - p₀ - v₀ * st.2.2.2 - c / 2 * st.2.2.2 ^ 2 ≤ 0)
        · apply dIle
            (fun st : MotionState => st.1 - p₀ - v₀ * st.2.2.2 - c / 2 * st.2.2.2 ^ 2)
            (fun st : MotionState => st.2.1 - v₀ - c * st.2.2.2)
          · ode_deriv
          · intro st hst; subst st; simp
          · intro st hst; exact hst.2
        · apply dW
          intro st hst
          rcases hst with ⟨⟨⟨⟨hdom, hab⟩, ht⟩, hv⟩, hp⟩
          exact ⟨hab, ht, hdom.1, hdom.2, by linarith, by linarith⟩

private theorem acceleration_le (params : Parameters) (track : Track)
    (hB : Bounds params track) (al p v ab : ℝ) (hv : 0 ≤ v) (ha : ab ≤ 0) :
    acceleration params track (al + max ab params.abmax) p v ≤ al + params.ms := by
  rcases hB with ⟨_, _, h1, h2, _, _, _, hab, _, hs, hc, _⟩
  have hmax := max_le ha hab.le
  have hs' := (abs_le.mp (hs p)).2
  have hr1 := mul_nonpos_of_nonpos_of_nonneg h1.le hv
  have hr2 := mul_nonpos_of_nonpos_of_nonneg h2.le (sq_nonneg v)
  dsimp [acceleration, resistance]
  linarith [hc p]

private def ConservativeInvariant (params : Parameters) (e : ℝ) (s : Train) : Prop :=
  0 ≤ s.v ∧ s.ab ≤ 0 ∧ s.v ^ 2 + 2 * (params.bmax - params.ms) * (s.p - e) < 0

private theorem conservative_braking (params : Parameters) (track : Track) (e : ℝ)
    (hB : Bounds params track) :
    Ensures (evolve (motionODE params track (-params.bmax) params.mp) (motionDomain params))
      (fun st : MotionState => st.2.2.1 ≤ 0 ∧
        st.2.1 ^ 2 + 2 * (params.bmax - params.ms) * (st.1 - e) < 0)
      (fun st : MotionState => 0 ≤ st.2.1 ∧ st.2.2.1 ≤ 0 ∧
        st.2.1 ^ 2 + 2 * (params.bmax - params.ms) * (st.1 - e) < 0) := by
  apply dC (cut := fun st : MotionState => st.2.2.1 ≤ 0)
  · apply dIle (fun st : MotionState => st.2.2.1) (fun _ => params.mp)
    · ode_deriv
    · intro st hst; exact hst.1
    · intro st _; exact hB.2.2.2.2.2.2.2.2.1.le
  · apply dC (cut := fun st : MotionState =>
        st.2.1 ^ 2 + 2 * (params.bmax - params.ms) * (st.1 - e) < 0)
    · apply dIlt
        (fun st : MotionState => st.2.1 ^ 2 +
          2 * (params.bmax - params.ms) * (st.1 - e))
        (fun st : MotionState => 2 * st.2.1 *
          acceleration params track (-params.bmax + max st.2.2.1 params.abmax) st.1 st.2.1 +
          2 * (params.bmax - params.ms) * st.2.1)
      · ode_deriv
      · intro st hst; exact hst.2
      · intro st hst
        have ha := acceleration_le params track hB (-params.bmax) st.1 st.2.1 st.2.2.1
          hst.1.2 hst.2
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hst.1.2
          (show acceleration params track (-params.bmax + max st.2.2.1 params.abmax)
            st.1 st.2.1 + params.bmax - params.ms ≤ 0 by linarith)]
    · apply dW
      intro st hst
      exact ⟨hst.1.1.2, hst.1.2, hst.2⟩

private theorem conservative_free (params : Parameters) (track : Track)
    (e al c p₀ v₀ : ℝ) (hB : Bounds params track) (hv₀ : 0 ≤ v₀) (hc : 0 ≤ c)
    (hbound : ∀ p v, 0 ≤ v → acceleration params track al p v ≤ c)
    (hguard : v₀ * params.T + c / 2 * params.T ^ 2 +
      brakeDistConservative params (v₀ + c * params.T) < e - p₀) :
    Ensures (evolve (motionODE params track al 0) (motionDomain params))
      (fun st : MotionState => st = (p₀, v₀, 0, 0))
      (fun st : MotionState => 0 ≤ st.2.1 ∧ st.2.2.1 ≤ 0 ∧
        st.2.1 ^ 2 + 2 * (params.bmax - params.ms) * (st.1 - e) < 0) := by
  intro st hst final hfinal
  obtain ⟨ha, ht, hT, hv, hvel, hpos⟩ :=
    free_evolve_bounds params track al c p₀ v₀ hB.2.2.2.2.2.2.2.1.le hbound
      st hst final hfinal
  have hb := hB.2.2.2.2.2.2.1
  have hp : final.1 ≤ p₀ + v₀ * params.T + c / 2 * params.T ^ 2 := by
    calc
      final.1 ≤ p₀ + v₀ * final.2.2.2 + c / 2 * final.2.2.2 ^ 2 := hpos
      _ ≤ p₀ + v₀ * params.T + c / 2 * params.T ^ 2 := by gcongr
  have hv' : final.2.1 ≤ v₀ + c * params.T := by
    calc
      final.2.1 ≤ v₀ + c * final.2.2.2 := hvel
      _ ≤ v₀ + c * params.T := by gcongr
  have hsq : final.2.1 ^ 2 ≤ (v₀ + c * params.T) ^ 2 := by nlinarith
  have hd : 0 < 2 * (params.bmax - params.ms) := by positivity
  have hg := (div_lt_iff₀ hd).mp (show
      (v₀ + c * params.T) ^ 2 / (2 * (params.bmax - params.ms)) <
        e - p₀ - (v₀ * params.T + c / 2 * params.T ^ 2) by
    dsimp [brakeDistConservative] at hguard
    linarith)
  exact ⟨hv, ha.le, by nlinarith⟩

private theorem trainProg_invariant (params : Parameters) (guard : Train → Prop)
    (dyn : Train → SetM Train) (inv : Train → Prop)
    (hstep : ∀ train, inv train → ∀ controlled ∈ SetM.run (control params guard train),
      ∀ res ∈ SetM.run (dyn controlled), inv res) :
    ∀ train, inv train → ∀ res ∈ SetM.run (trainProg params guard dyn train), inv res := by
  intro train hinit res hres
  apply SetM.of_wp_run_mem hres
  unfold trainProg
  vcgen (errorOnMissingSpec := false) invariants
  | inv1 => fun _ _ train => inv train
  all_goals simp_all only [binderNameHint]
  rename_i state hinv
  intro controlled hcontrolled
  vcgen (errorOnMissingSpec := false)
  simp only [SetM.wp_pure, binderNameHint]
  change ∀ final ∈ SetM.run (dyn controlled), inv final
  exact hstep state hinv controlled hcontrolled

private theorem conservative_step (params : Parameters) (track : Track) (e c : ℝ)
    (guard : Train → Prop) (hB : Bounds params track) (hc : 0 ≤ c)
    (hbound : ∀ al, al < params.amax → ∀ p v, 0 ≤ v → acceleration params track al p v ≤ c)
    (hguard : ∀ s, guard s → s.v * params.T + c / 2 * params.T ^ 2 +
      brakeDistConservative params (s.v + c * params.T) < e - s.p)
    (train : Train) (hinv : ConservativeInvariant params e train) :
    ∀ controlled ∈ SetM.run (control params guard train),
      ∀ res ∈ SetM.run (dynamics params track controlled), ConservativeInvariant params e res := by
  intro controlled hcontrolled
  apply SetM.of_wp_run_mem hcontrolled
  unfold control
  vcgen (errorOnMissingSpec := false)
  · rename_i initial hfree htest hchoice final hrun
    apply SetM.of_wp_run_mem hrun
    unfold dynamics
    vcgen (errorOnMissingSpec := false)
    simp only [SetM.wp_pure, binderNameHint]
    exact conservative_free params track e al c initial.p initial.v hB hinv.1 hc
      (hbound al hchoice.2) (hguard train htest) _ rfl
  · rename_i initial hfree final hrun
    apply SetM.of_wp_run_mem hrun
    unfold dynamics
    vcgen (errorOnMissingSpec := false)
    simp only [SetM.wp_pure, binderNameHint]
    exact conservative_braking params track e hB _ ⟨hinv.2.1, hinv.2.2⟩

/-- The literal signed differential quantifiers force constant track maps. -/
private theorem track_constant (params : Parameters) (track : Track)
    (hT : TrackBounds params track) :
    params.hmax = 0 ∧ params.ccft = 0 ∧
      (∀ p, track.slope p = track.slope 0) ∧ (∀ p, track.curve p = track.curve 0) := by
  rcases hT with ⟨hB, _, _, hh, _, hc, _, hlimited⟩
  have hh₀ : params.hmax = 0 := by
    have h := hlimited.1 (-1) 0
    nlinarith [abs_nonneg (deriv track.slope 0 * (-1))]
  have hc₀ : params.ccft = 0 := by
    have h := hlimited.2 (-1) 0
    nlinarith [abs_nonneg (deriv track.curve 0 * (-1))]
  have hsmooth := hB.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨hh₀, hc₀, ?_, ?_⟩
  · have hd : ∀ p, deriv track.slope p = 0 := by
      intro p
      have h := hlimited.1 1 p
      simpa [hh₀] using h
    exact fun p => is_const_of_deriv_eq_zero (hsmooth.1.differentiable (by simp)) hd p 0
  · have hd : ∀ p, deriv track.curve p = 0 := by
      intro p
      have h := hlimited.2 1 p
      simpa [hc₀] using h
    exact fun p => is_const_of_deriv_eq_zero (hsmooth.2.differentiable (by simp)) hd p 0

private theorem air_step (params : Parameters) (track : Track) (e : ℝ)
    (guard : Train → Prop) (bookkeeping : Train → ℝ) (hB : Bounds params track)
    (hfree : ∀ s, 0 ≤ s.v → guard s → ∃ c q : ℝ, 0 ≤ q ∧ q ≤ c ∧
      (∀ al, al < params.amax → ∀ p v, s.v ≤ v → acceleration params track al p v ≤ q) ∧
      s.v * params.T + c / 2 * params.T ^ 2 + brakeDistAir params (s.v + q * params.T) 0 <
        e - s.p)
    (train : Train) (hinv : AirInvariant params e train) :
    ∀ controlled ∈ SetM.run (control params guard train),
      ∀ res ∈ SetM.run (splitDynamics params track
        { controlled with ab0 := bookkeeping controlled }), AirInvariant params e res := by
  intro controlled hcontrolled
  apply SetM.of_wp_run_mem hcontrolled
  unfold control
  vcgen (errorOnMissingSpec := false)
  · rename_i initial hchoice htest hal final hrun
    obtain ⟨c, q, hq, hqc, hacc, hmargin⟩ := hfree train hinv.1 htest
    have hb := hB.2.2.2.2.2.2.1
    have hm := hB.2.2.2.2.2.2.2.2.1
    have hmax := hB.2.2.2.2.2.2.2.1
    have hT := hB.2.2.2.2.2.1.le
    let driving : Train := { train with al, ab := 0, mb := 0 }
    obtain ⟨hab, hv, hvel, hpos⟩ := split_free_bounds params track c q
      { driving with ab0 := bookkeeping driving } hmax hT hq hqc
      rfl rfl rfl hinv.1 (hacc al hal.2) final hrun
    have hupper : 0 ≤ initial.v + q * params.T := add_nonneg hinv.1 (mul_nonneg hq hT)
    have hD := Braking.air_mono params hb hm hmax hv hupper hvel
    refine ⟨hv, hab.le, ?_⟩
    rw [hab, max_eq_left hmax.le]
    dsimp only at hmargin hpos hD
    linarith
  · rename_i initial hchoice final hrun
    let braking : Train := { train with al := -params.bmax, mb := params.mp }
    exact split_braking params track e hB { braking with ab0 := bookkeeping braking }
      rfl rfl hinv final hrun

private theorem air_invariant_initial (params : Parameters) (track : Track) (e : ℝ)
    (train : Train) (hB : Bounds params track)
    (hinit : Initial (fun v => brakeDistAir params v 0) e train) : AirInvariant params e train := by
  rcases hinit with ⟨hv, hab, _, hmargin⟩
  refine ⟨hv, hab.le, ?_⟩
  rw [hab, max_eq_left hB.2.2.2.2.2.2.2.1.le]
  linarith

private theorem air_invariant_safe (params : Parameters) (track : Track) (e : ℝ)
    (hB : Bounds params track) (res : Train) (hinv : AirInvariant params e res) :
    WithinAuthority e res := by
  have hmax := hB.2.2.2.2.2.2.2.1
  have hnonneg := (Braking.air_facts params res.v (max res.ab params.abmax)
    hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2.2.1 hmax hinv.1
    (max_le hinv.2.1 hmax.le) (le_max_right _ _)).1
  have hmargin := hinv.2.2
  dsimp [WithinAuthority]
  linarith

private theorem track_estimates (params : Parameters) (track : Track)
    (hT : TrackBounds params track) :
    let c := params.amax + track.slope 0 + track.curve 0
    0 < c ∧ (∀ p v, upperAcceleration params track p v = c) ∧
      (∀ p v, acceleration params track params.amax p v = c + resistance params v) := by
  obtain ⟨hh, hc, hs, hcurve⟩ := track_constant params track hT
  have hB := hT.1
  refine ⟨?_, ?_, ?_⟩
  · have hsl := (abs_le.mp (hB.2.2.2.2.2.2.2.2.2.1 0)).1
    have hcv := hT.2.2.2.2.2.2.1 0
    have hacc := hT.2.2.1
    linarith
  · intro p v
    simp [upperAcceleration, upperSlope, upperCurve, hh, hc, hs p, hcurve p,
      min_eq_left (abs_le.mp (hB.2.2.2.2.2.2.2.2.2.1 0)).2,
      min_eq_left (hB.2.2.2.2.2.2.2.2.2.2.1 0)]
  · intro p v
    dsimp [acceleration]
    rw [hs p, hcurve p]
    ring

private def FreeChoice (params : Parameters) (track : Track) (e : ℝ) (s : Train) : Prop :=
  ∃ c q : ℝ, 0 ≤ q ∧ q ≤ c ∧
    (∀ al, al < params.amax → ∀ p v, s.v ≤ v → acceleration params track al p v ≤ q) ∧
    s.v * params.T + c / 2 * params.T ^ 2 + brakeDistAir params (s.v + q * params.T) 0 < e - s.p

private theorem resistance_nonpos (params : Parameters) (track : Track)
    (hB : Bounds params track) (v : ℝ) (hv : 0 ≤ v) : resistance params v ≤ 0 := by
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hB.2.2.1.le hv)
    (mul_nonpos_of_nonpos_of_nonneg hB.2.2.2.1.le (sq_nonneg v))

private theorem air_free_choice (params : Parameters) (track : Track) (e : ℝ)
    (hT : TrackBounds params track) (s : Train) (hv : 0 ≤ s.v)
    (hsafe : stopDistAir params track s.p s.v < e - s.p) : FreeChoice params track e s := by
  obtain ⟨hc, hupper, hacc⟩ := track_estimates params track hT
  let c := params.amax + track.slope 0 + track.curve 0
  refine ⟨c, c, hc.le, le_rfl, ?_, ?_⟩
  · intro al hal p v hle
    have hR := resistance_nonpos params track hT.1 v (hv.trans hle)
    have hA := hacc p v
    have heq : acceleration params track al p v =
        acceleration params track params.amax p v + al - params.amax := by
      dsimp [acceleration]; ring
    rw [heq, hA]
    dsimp [c]
    linarith
  · simpa only [stopDistAir, upperDistance, upperVelocity, hupper] using hsafe

private theorem taylor_free_choice (params : Parameters) (track : Track) (e : ℝ)
    (hT : TrackBounds params track) (s : Train) (hv : 0 ≤ s.v)
    (hsafe : TaylorSafe params track e s) : FreeChoice params track e s := by
  rcases hsafe with hsafe | ⟨hpositive, hsafe⟩
  · exact air_free_choice params track e hT s hv hsafe
  · obtain ⟨hc, hupper, hacc⟩ := track_estimates params track hT
    let c := params.amax + track.slope 0 + track.curve 0
    let q := c + resistance params s.v
    have hq : 0 ≤ q := by rw [hacc] at hpositive; exact hpositive.le
    have hqc : q ≤ c := by
      have hR := resistance_nonpos params track hT.1 s.v hv
      dsimp [q]; linarith
    refine ⟨c, q, hq, hqc, ?_, ?_⟩
    · intro al hal p v hle
      have hsq : s.v ^ 2 ≤ v ^ 2 := by nlinarith
      have hR : resistance params v ≤ resistance params s.v := by
        exact add_le_add (mul_le_mul_of_nonpos_left hle hT.1.2.2.1.le)
          (mul_le_mul_of_nonpos_left hsq hT.1.2.2.2.1.le)
      have heq : acceleration params track al p v =
          acceleration params track params.amax p v + al - params.amax := by
        dsimp [acceleration]; ring
      rw [heq, hacc]
      dsimp [q, c]
      linarith
    · simpa only [stopDistTaylor, upperDistance, taylorVelocity, hupper] using hsafe

/-!
## Conservative controller
-/

/--
Theorem IV.1 / `IV_I_conservative.kyx`: conservative distance estimates suffice
for safety even though the continuous motion includes all FRA forces.
-/
theorem conservative_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      Bounds params track → Initial (brakeDistConservative params) e train →
        ∀ res ∈ SetM.run (conservativeProg params track e train),
          WithinAuthority e res := by
  intro params track e train hB hinit res hrun
  have hb := hB.2.2.2.2.2.2.1
  have hc : 0 ≤ params.amax + params.ms := by linarith [hB.1, hB.2.2.2.2.1]
  have hinv : ConservativeInvariant params e train := by
    rcases hinit with ⟨hv, ha, _, hmargin⟩
    have hd : 0 < 2 * (params.bmax - params.ms) := by positivity
    have hm := (div_lt_iff₀ hd).mp hmargin
    exact ⟨hv, ha.le, by nlinarith⟩
  have hfinal := trainProg_invariant params
    (fun s => stopDistConservative params s.v < e - s.p) (dynamics params track)
    (ConservativeInvariant params e)
    (conservative_step params track e (params.amax + params.ms) _ hB hc
      (by
        intro al hal p v hv
        have ha := acceleration_le params track hB al p v 0 hv le_rfl
        have hmax : max (0 : ℝ) params.abmax = 0 := max_eq_left hB.2.2.2.2.2.2.2.1.le
        simp only [hmax, add_zero] at ha
        linarith)
      (by intro s hs; exact hs)) train hinv res hrun
  dsimp [ConservativeInvariant] at hfinal
  dsimp [WithinAuthority]
  nlinarith [sq_nonneg res.v]

/-!
## Slope-and-curve controller
-/

/-- Theorem V.1 / `V_I_slopecurve.kyx`: track-aware estimates preserve safety. -/
theorem slope_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (brakeDistConservative params) e train →
        ∀ res ∈ SetM.run (slopeProg params track e train),
          WithinAuthority e res := by
  intro params track e train hT hinit res hrun
  have hB := hT.1
  have hb := hB.2.2.2.2.2.2.1
  obtain ⟨hh, hc, hs, hcurve⟩ := track_constant params track hT
  let c := params.amax + track.slope 0 + track.curve 0
  have hc₀ : 0 ≤ c := by
    have hsl := (abs_le.mp (hB.2.2.2.2.2.2.2.2.2.1 0)).1
    have hcv := hT.2.2.2.2.2.2.1 0
    have hacc := hT.2.2.1
    dsimp [c]
    linarith
  have hinv : ConservativeInvariant params e train := by
    rcases hinit with ⟨hv, ha, _, hmargin⟩
    have hd : 0 < 2 * (params.bmax - params.ms) := by positivity
    have hm := (div_lt_iff₀ hd).mp hmargin
    exact ⟨hv, ha.le, by nlinarith⟩
  have hfinal := trainProg_invariant params
    (fun s => stopDistSlope params track s.p s.v < e - s.p) (dynamics params track)
    (ConservativeInvariant params e)
    (conservative_step params track e c _ hB hc₀
      (by
        intro al hal p v hv
        have hr₁ := mul_nonpos_of_nonpos_of_nonneg hB.2.2.1.le hv
        have hr₂ := mul_nonpos_of_nonpos_of_nonneg hB.2.2.2.1.le (sq_nonneg v)
        dsimp [acceleration, resistance, c]
        rw [hs p, hcurve p]
        linarith)
      (by
        intro s hguard
        simpa [stopDistSlope, upperDistance, upperVelocity, upperAcceleration, upperSlope,
          upperCurve, hh, hc, hs s.p, hcurve s.p, c,
          min_eq_left (abs_le.mp (hB.2.2.2.2.2.2.2.2.2.1 0)).2,
          min_eq_left (hB.2.2.2.2.2.2.2.2.2.2.1 0)] using hguard)) train hinv res hrun
  dsimp [ConservativeInvariant] at hfinal
  dsimp [WithinAuthority]
  nlinarith [sq_nonneg res.v]

/-!
## Air-brake controller
-/

/--
Theorem V.2 / `V_II_airbrakes.kyx`: accounting for air-brake buildup permits the
tighter initial margin and stopping estimate, with Model 3's mode-split dynamics.
-/
theorem air_brake_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (fun v => brakeDistAir params v 0) e train →
        ∀ res ∈ SetM.run (airBrakeProg params track e train),
          WithinAuthority e res := by
  intro params track e train hT hinit res hrun
  apply air_invariant_safe params track e hT.1 res
  exact trainProg_invariant params
    (fun s => stopDistAir params track s.p s.v < e - s.p)
    (fun s => splitDynamics params track { s with ab0 := s.ab })
    (AirInvariant params e)
    (air_step params track e _ (fun s => s.ab) hT.1
      (air_free_choice params track e hT))
    train (air_invariant_initial params track e train hT.1 hinit) res hrun

/-!
## Taylor controller and physical instantiation
-/

/-- Theorem V.3 / `V_III_taylor.kyx`, with the artifact's guarded Taylor test and fallback. -/
theorem taylor_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (fun v => brakeDistAir params v 0) e train →
        ∀ res ∈ SetM.run (taylorProg params track e train),
          WithinAuthority e res := by
  intro params track e train hT hinit res hrun
  apply air_invariant_safe params track e hT.1 res
  exact trainProg_invariant params (TaylorSafe params track e)
    (fun s => splitDynamics params track { s with ab0 := s.ab0 })
    (AirInvariant params e)
    (air_step params track e _ (fun s => s.ab0) hT.1
      (taylor_free_choice params track e hT))
    train (air_invariant_initial params track e train hT.1 hinit) res hrun

/--
Corollary VI.1 / `VI_I_taylor_freight.kyx`: safety after substituting FRA force
coefficients and track maps. Bounds and initial margin are required on the
instantiated model, just as in the artifact; physical coefficient signs alone
do not establish these track and braking assumptions.
-/
theorem freight_safe :
    ∀ (freight : Freight) (params : Parameters) (e : ℝ) (train : Train),
      freight.Smooth → TrackBounds (freight.parameters params) freight.track →
        Initial (fun v => brakeDistAir (freight.parameters params) v 0) e train →
          ∀ res ∈ SetM.run (freightProg freight params e train),
            WithinAuthority e res := by
  intro freight params e train _ hT hinit res hrun
  exact taylor_safe (freight.parameters params) freight.track e train hT hinit res hrun

end

end EMSOFT22
