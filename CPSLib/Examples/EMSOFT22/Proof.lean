import CPSLib.Examples.EMSOFT22.Model
import CPSLib.Tactic.OdeDeriv
import CPSLib.Stdlib.Helpers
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

The track-aware proofs follow the artifacts' differential cuts for free driving: speed
first stays below the conservative bound `baseUpperVelocity`, so slope and curve rise by
at most `hmax` and `ccft` times that speed per unit time (`LimitedTrackChange` at the
train's nonnegative speed). They therefore stay below `upperSlope` and `upperCurve`,
which bounds the acceleration by `upperAcceleration`. The Taylor proof additionally
uses that Davis resistance decreases with speed. The freight corollary specializes the
abstract Taylor theorem.
-/

open CPSLib

namespace EMSOFT22

open Std.WP
open scoped Topology
set_option experimental.vcgen true
set_option experimental.intrinsic true

noncomputable section

/--
Assumptions on the constants and track maps shared by all controllers: the locomotive
can accelerate, the brakes overcome the steepest downhill slope `ms`, Davis resistance
decelerates, air brakes decelerate and build up, slope is bounded by `ms`, and curves
only decelerate. Smoothness makes dL's interpretation of the uninterpreted track maps
explicit. (see Eq. (6))
-/
@[reducible]
def Bounds (params : Parameters) (track : Track) : Prop :=
  0 < params.amax ∧ 0 < params.bmax ∧ params.a1 < 0 ∧ params.a2 < 0 ∧
    0 ≤ params.ms ∧ 0 < params.T ∧ 0 < params.bmax - params.ms ∧
    params.abmax < 0 ∧ params.mp < 0 ∧
    (∀ p, |track.slope p| ≤ params.ms) ∧ (∀ p, track.curve p ≤ 0) ∧ track.Smooth

/--
Track changes are gradual: while the train moves at speed `x' ≥ 0`, slope and curve change
at a rate of at most `hmax * x'` and `ccft * x'`. (see Eq. (9))

The paper and the artifact quantify over all `x'`, including negative ones. That forces
`hmax = ccft = 0` and constant track maps. The artifact's proof only uses the premise with
`x'` the train's speed, which is nonnegative, so `0 ≤ x'` is added here. In dL, the
differential `(slope(x))'` of a smooth map is `deriv slope x * x'`.
-/
@[reducible]
def LimitedTrackChange (params : Parameters) (track : Track) : Prop :=
  (∀ x' x : ℝ, 0 ≤ x' → |deriv track.slope x * x'| ≤ params.hmax * x') ∧
    (∀ x' x : ℝ, 0 ≤ x' → |deriv track.curve x * x'| ≤ params.ccft * x')

/--
The assumptions of the track-aware controllers: in addition to `Bounds`, the locomotive
overcomes the steepest uphill slope and curve, curve acceleration is bounded below by
`mc`, and track changes are gradual. (see Eq. (9))
-/
@[reducible]
def TrackBounds (params : Parameters) (track : Track) : Prop :=
  Bounds params track ∧ 0 < params.amax - params.ms ∧
    0 < params.amax - params.ms + params.mc ∧
    0 ≤ params.hmax ∧ params.mc ≤ 0 ∧ 0 ≤ params.ccft ∧
    (∀ p, params.mc ≤ track.curve p) ∧ LimitedTrackChange params track

/--
The train initially moves forward with released air brakes, and could stop before `e`
by braking immediately, according to the braking distance `brakeDist`. (see Eq. (6))
-/
@[reducible]
def Initial (brakeDist : ℝ → ℝ) (e : ℝ) (train : Train) : Prop :=
  0 ≤ train.v ∧ train.ab = 0 ∧ train.mb = 0 ∧ brakeDist train.v < e - train.p

/-- The train is strictly before the end of its movement authority. -/
@[reducible]
def WithinAuthority (e : ℝ) (train : Train) : Prop := 0 < e - train.p

namespace Braking

private theorem ramp_facts (params : Parameters) (v ab : ℝ)
    (hb : 0 < params.bmax - params.ms) (hm : params.mp < 0)
    (hv : 0 ≤ v) (ha : ab ≤ 0) :
    0 ≤ buildupStoppingTime params v ab ∧
      v - (params.bmax - params.ms - ab) * buildupStoppingTime params v ab +
        params.mp / 2 * buildupStoppingTime params v ab ^ 2 = 0 ∧
      0 < params.bmax - params.ms - ab - params.mp * buildupStoppingTime params v ab := by
  set b := params.bmax - params.ms - ab
  have hb' : 0 < b := by dsimp [b]; linarith
  have hd : 0 < b ^ 2 - 2 * params.mp * v := by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hm.le hv]
  have hs := Real.sq_sqrt hd.le
  have hz := Real.sqrt_nonneg (b ^ 2 - 2 * params.mp * v)
  have hbz : b ≤ Real.sqrt (b ^ 2 - 2 * params.mp * v) := by nlinarith
  have hr : params.mp * buildupStoppingTime params v ab =
      b - Real.sqrt (b ^ 2 - 2 * params.mp * v) := by
    simp [buildupStoppingTime, b, abs_of_nonneg hz, hm.ne, mul_div_cancel₀]
  have hr0 : 0 ≤ buildupStoppingTime params v ab := by nlinarith
  refine ⟨hr0, ?_, ?_⟩
  · nlinarith [sq_nonneg (params.mp * buildupStoppingTime params v ab - b)]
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
  have hrfun : (fun y => buildupStoppingTime params (v y) (ab y)) =
      (fun y => (params.bmax - params.ms - ab y -
        Real.sqrt ((params.bmax - params.ms - ab y) ^ 2 - 2 * params.mp * v y)) /
          params.mp) := by
    funext y
    simp only [buildupStoppingTime, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← hrfun] at hr
  have ht := ((hasDerivWithinAt_const x s params.abmax).sub ha).div_const params.mp
  change HasDerivWithinAt (fun y => saturationTime params (ab y)) _ s x at ht
  change HasDerivWithinAt
    (fun y => airFormula params (v y) (ab y)
      (min (saturationTime params (ab y)) (buildupStoppingTime params (v y) (ab y)))) _ s x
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
  have htr : t ≤ buildupStoppingTime params v ab := min_le_right _ _
  have hb₀ : 0 < b := by dsimp [b]; linarith
  have hB₀ : 0 < B := by dsimp [B]; linarith
  have hvf : 0 ≤ vf := by
    have hdiff : 0 ≤ buildupStoppingTime params v ab - t := by linarith
    have hfactor : 0 ≤ b - params.mp / 2 * (buildupStoppingTime params v ab + t) := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hm.le (add_nonneg hr₀ ht₀)]
    have heq : vf = (buildupStoppingTime params v ab - t) *
        (b - params.mp / 2 * (buildupStoppingTime params v ab + t)) := by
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
    by_cases h : saturationTime params ab ≤ buildupStoppingTime params v ab
    · have ht : t = saturationTime params ab := min_eq_left h
      have heq : 1 + (-b + params.mp * t) / B = 0 := by
        rw [ht, hsat]
        dsimp [b, B]
        field_simp [show params.bmax - params.ms - params.abmax ≠ 0 from hB₀.ne']
        ring
      rw [heq, mul_zero]
    · have ht : t = buildupStoppingTime params v ab := min_eq_right (le_of_not_ge h)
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

private theorem air_ramp_braking (params : Parameters) (track : Track) (e : ℝ)
    (domain : MotionState → Prop) (hB : Bounds params track)
    (hdom : ∀ st, domain st → 0 ≤ st.2.1 ∧ params.abmax ≤ st.2.2.1) :
    Ensures (evolve (motionODE params track (-params.bmax) params.mp) domain)
      (fun st : MotionState => st.2.2.1 ≤ 0 ∧
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0)
      (fun st : MotionState => 0 ≤ st.2.1 ∧ st.2.2.1 ≤ 0 ∧
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0) := by
  have hb := hB.2.2.2.2.2.2.1
  have hm := hB.2.2.2.2.2.2.2.2.1
  have hmax := hB.2.2.2.2.2.2.2.1
  apply dC (cut := fun st : MotionState => st.2.2.1 ≤ 0)
  · apply dIle (fun st : MotionState => st.2.2.1) (fun _ => params.mp)
    · ode_deriv
    · intro st hst; exact hst.1
    · intro st _; exact hm.le
  · apply dC (cut := fun st : MotionState =>
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0)
    · apply dIlt
        (fun st : MotionState => brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) +
          st.1 - e)
        (fun st : MotionState => Braking.speedGradient params st.2.1 st.2.2.1 *
          acceleration params track (-params.bmax + max st.2.2.1 params.abmax) st.1 st.2.1 +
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
        have hab := (hdom st hst.1).2
        rw [max_eq_left hab]
        have hf := Braking.air_facts params st.2.1 st.2.2.1 hb hm hmax
          (hdom st hst.1).1 hst.2 hab
        have ha := acceleration_base_le params track hB (-params.bmax + st.2.2.1)
          st.1 st.2.1 (hdom st hst.1).1
        nlinarith [mul_nonneg hf.2.1 (show 0 ≤
          -(params.bmax - params.ms - st.2.2.1) -
            acceleration params track (-params.bmax + st.2.2.1) st.1 st.2.1 by linarith)]
    · apply dW
      intro st hst
      exact ⟨(hdom st hst.1.1).1, hst.1.2, hst.2⟩

private theorem air_saturated_braking (params : Parameters) (track : Track) (e : ℝ)
    (domain : MotionState → Prop) (hB : Bounds params track)
    (hdom : ∀ st, domain st → 0 ≤ st.2.1 ∧ st.2.2.1 ≤ params.abmax) :
    Ensures (evolve (motionODE params track (-params.bmax) params.mp) domain)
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
        acceleration params track (-params.bmax + max st.2.2.1 params.abmax) st.1 st.2.1 /
          (2 * (params.bmax - params.ms - params.abmax)) + st.2.1)
    · intro path interval hODE hDomain t ht
      have hp := OdeDeriv.hasDerivWithinAt_fst (hODE t ht)
      have hv := OdeDeriv.hasDerivWithinAt_fst
        (OdeDeriv.hasDerivWithinAt_snd (hODE t ht))
      have hd := (((hv.pow 2).div_const
        (2 * (params.bmax - params.ms - params.abmax))).add hp).sub_const e
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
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
      rw [max_eq_right (hdom st hst).2]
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

/-- Along a motion, a differentiable track map changes at its derivative times the speed. -/
private theorem hasPrime_track (params : Parameters) (track : Track) (al mb : ℝ)
    (domain : MotionState → Prop) (g : ℝ → ℝ) (hg : Differentiable ℝ g) (c₀ k : ℝ) :
    HasPrime (Evolvable.denotation (motionODE params track al mb)) domain
      (fun st : MotionState => g st.1 - c₀ - k * st.2.2.2)
      (fun st : MotionState => deriv g st.1 * st.2.1 - k) := by
  intro path interval hODE _ t ht
  have hp := OdeDeriv.hasDerivWithinAt_fst (hODE t ht)
  have hc := OdeDeriv.hasDerivWithinAt_snd (OdeDeriv.hasDerivWithinAt_snd
    (OdeDeriv.hasDerivWithinAt_snd (hODE t ht)))
  have h := (((hg (path t).1).hasDerivAt.comp_hasDerivWithinAt t hp).sub_const c₀).sub
    (hc.const_mul k)
  convert h using 1
  · funext u; simp
  · obtain ⟨p, v, ab, τ⟩ := path t
    simp [motionODE]

/--
What free driving keeps, starting at `(p₀, v₀)` with released air brakes: the clock runs,
speed stays below the conservative bound, slope and curve rise by at most `hmax` and
`ccft` times the conservative speed bound `baseUpperVelocity` per unit time, and speed
and position stay below the bounds for acceleration `q` and `c`.
-/
private def TrackFree (params : Parameters) (track : Track) (q c p₀ v₀ : ℝ)
    (st : MotionState) : Prop :=
  st.2.2.1 = 0 ∧ 0 ≤ st.2.2.2 ∧
    st.2.1 ≤ v₀ + (params.amax + params.ms) * st.2.2.2 ∧
    track.slope st.1 ≤
      track.slope p₀ + params.hmax * baseUpperVelocity params v₀ * st.2.2.2 ∧
    track.curve st.1 ≤
      track.curve p₀ + params.ccft * baseUpperVelocity params v₀ * st.2.2.2 ∧
    st.2.1 ≤ v₀ + q * st.2.2.2 ∧
    st.1 ≤ p₀ + v₀ * st.2.2.2 + c / 2 * st.2.2.2 ^ 2

private theorem trackFree_start (params : Parameters) (track : Track) (q c p v : ℝ) :
    TrackFree params track q c p v (p, v, 0, 0) := by
  simp [TrackFree]

/-- A slope that has risen by at most `hmax * u * t` within one period is below `upperSlope`. -/
private theorem slope_le_upper (params : Parameters) (track : Track) (hB : Bounds params track)
    (p₀ v₀ p t : ℝ) (hk : 0 ≤ params.hmax * baseUpperVelocity params v₀)
    (ht : t ≤ params.T)
    (hs : track.slope p ≤
      track.slope p₀ + params.hmax * baseUpperVelocity params v₀ * t) :
    track.slope p ≤ upperSlope params track p₀ v₀ := by
  apply le_min
  · nlinarith [mul_nonneg hk (sub_nonneg.mpr ht)]
  · exact (abs_le.mp (hB.2.2.2.2.2.2.2.2.2.1 p)).2

/-- A curve acceleration that has risen by at most `ccft * u * t` is below `upperCurve`. -/
private theorem curve_le_upper (params : Parameters) (track : Track) (hB : Bounds params track)
    (p₀ v₀ p t : ℝ) (hk : 0 ≤ params.ccft * baseUpperVelocity params v₀)
    (ht : t ≤ params.T)
    (hc : track.curve p ≤
      track.curve p₀ + params.ccft * baseUpperVelocity params v₀ * t) :
    track.curve p ≤ upperCurve params track p₀ v₀ := by
  apply le_min
  · nlinarith [mul_nonneg hk (sub_nonneg.mpr ht)]
  · exact hB.2.2.2.2.2.2.2.2.2.2.1 p

/--
Free driving with locomotive acceleration `al ≤ amax` keeps `TrackFree`, provided the
acceleration is at most `q` whenever speed is at least `v₀` and slope and curve are below
their bounds `upperSlope` and `upperCurve`. This is the artifacts' chain of differential
cuts: the conservative speed bound, then slope and curve, then speed and position.
-/
private theorem track_free (params : Parameters) (track : Track)
    (hT : TrackBounds params track) (al q c p₀ v₀ : ℝ) (domain : MotionState → Prop)
    (hdom : ∀ st, domain st → st.2.2.2 ≤ params.T ∧ 0 ≤ st.2.1)
    (hv₀ : 0 ≤ v₀) (hal : al ≤ params.amax) (hq : 0 ≤ q) (hqc : q ≤ c)
    (hacc : ∀ p v, v₀ ≤ v → track.slope p ≤ upperSlope params track p₀ v₀ →
      track.curve p ≤ upperCurve params track p₀ v₀ →
        acceleration params track al p v ≤ q) :
    Ensures (evolve (motionODE params track al 0) domain)
      (TrackFree params track q c p₀ v₀)
      (fun st => TrackFree params track q c p₀ v₀ st ∧ 0 ≤ st.2.1 ∧
        st.2.2.2 ≤ params.T) := by
  obtain ⟨hB, -, -, hh, -, hcc, -, hslope, hcurve⟩ := hT
  have hamax := hB.1
  have hms := hB.2.2.2.2.1
  have hTpos := hB.2.2.2.2.2.1
  have hmax := hB.2.2.2.2.2.2.2.1
  have hsmooth := hB.2.2.2.2.2.2.2.2.2.2.2
  have hK : 0 ≤ params.amax + params.ms := by linarith
  have hu : 0 ≤ baseUpperVelocity params v₀ := by
    dsimp [baseUpperVelocity]; positivity
  -- Speed below `v₀ + (amax + ms) t ≤ baseUpperVelocity` within one period.
  have hspeed : ∀ v t, v ≤ v₀ + (params.amax + params.ms) * t → t ≤ params.T →
      v ≤ baseUpperVelocity params v₀ := by
    intro v t hv ht
    dsimp [baseUpperVelocity]
    nlinarith [mul_le_mul_of_nonneg_left ht hK]
  apply dC (cut := fun st : MotionState => st.2.2.1 = 0)
  · apply dIeq (fun st : MotionState => st.2.2.1) (fun _ => 0)
    · ode_deriv
    · intro st hst; exact hst.1
    · intros; rfl
  apply dC (cut := fun st : MotionState => 0 ≤ st.2.2.2)
  · apply dIge (fun st : MotionState => st.2.2.2) (fun _ => 1)
    · ode_deriv
    · intro st hst; exact hst.2.1
    · intros; norm_num
  apply dC (cut := fun st : MotionState =>
    st.2.1 ≤ v₀ + (params.amax + params.ms) * st.2.2.2)
  · intro st hst
    apply evolve_speed_bound _ _ v₀ _ hK (fun _ => rfl) ?_ st ⟨hst.2.1, hst.2.2.1⟩
    rintro ⟨p, v, ab, t⟩ hstate -
    have hab : ab = 0 := hstate.1.2
    have hv : 0 ≤ v := (hdom _ hstate.1.1).2
    have h := acceleration_le params track hB al p v ab hv hab.le
    simp only [motionODE]
    linarith
  apply dC (cut := fun st : MotionState =>
    track.slope st.1 - track.slope p₀ -
      params.hmax * baseUpperVelocity params v₀ * st.2.2.2 ≤ 0)
  · apply dIle _ _ (hasPrime_track params track al 0 _ track.slope
      (hsmooth.1.differentiable (by simp)) (track.slope p₀)
      (params.hmax * baseUpperVelocity params v₀))
    · intro st hst; have := hst.2.2.2.1; linarith
    · rintro ⟨p, v, ab, t⟩ ⟨⟨⟨hd, -⟩, -⟩, hvt⟩
      obtain ⟨ht, hv⟩ := hdom _ hd
      have habs := (abs_le.mp (hslope v p hv)).2
      have hvu := hspeed v t hvt ht
      dsimp only
      nlinarith [mul_le_mul_of_nonneg_left hvu hh]
  apply dC (cut := fun st : MotionState =>
    track.curve st.1 - track.curve p₀ -
      params.ccft * baseUpperVelocity params v₀ * st.2.2.2 ≤ 0)
  · apply dIle _ _ (hasPrime_track params track al 0 _ track.curve
      (hsmooth.2.differentiable (by simp)) (track.curve p₀)
      (params.ccft * baseUpperVelocity params v₀))
    · intro st hst; have := hst.2.2.2.2.1; linarith
    · rintro ⟨p, v, ab, t⟩ ⟨⟨⟨⟨hd, -⟩, -⟩, hvt⟩, -⟩
      obtain ⟨ht, hv⟩ := hdom _ hd
      have habs := (abs_le.mp (hcurve v p hv)).2
      have hvu := hspeed v t hvt ht
      dsimp only
      nlinarith [mul_le_mul_of_nonneg_left hvu hcc]
  apply dC (cut := fun st : MotionState => st.2.1 ≤ v₀ + q * st.2.2.2)
  · intro st hst
    apply evolve_speed_bound _ _ v₀ q hq (fun _ => rfl) ?_ st
      ⟨hst.2.1, hst.2.2.2.2.2.1⟩
    rintro ⟨p, v, ab, t⟩ ⟨⟨⟨⟨⟨hd, hab⟩, -⟩, -⟩, hs⟩, hc⟩ hle
    obtain ⟨ht, -⟩ := hdom _ hd
    dsimp only at hab hs hc
    have hs' := slope_le_upper params track hB p₀ v₀ p t (mul_nonneg hh hu) ht (by linarith)
    have hc' := curve_le_upper params track hB p₀ v₀ p t (mul_nonneg hcc hu) ht (by linarith)
    have h := hacc p v hle hs' hc'
    simp only [motionODE, hab, max_eq_left hmax.le, add_zero]
    exact h
  apply dC (cut := fun st : MotionState =>
    st.1 - p₀ - v₀ * st.2.2.2 - c / 2 * st.2.2.2 ^ 2 ≤ 0)
  · apply dIle
      (fun st : MotionState => st.1 - p₀ - v₀ * st.2.2.2 - c / 2 * st.2.2.2 ^ 2)
      (fun st : MotionState => st.2.1 - v₀ - c * st.2.2.2)
    · ode_deriv
    · intro st hst; have h := hst.2.2.2.2.2.2; linarith
    · rintro ⟨p, v, ab, t⟩ ⟨⟨⟨⟨⟨⟨-, -⟩, ht⟩, -⟩, -⟩, -⟩, hvq⟩
      dsimp only at ht hvq ⊢
      nlinarith [mul_le_mul_of_nonneg_right hqc ht]
  apply dW
  rintro ⟨p, v, ab, t⟩
    ⟨⟨⟨⟨⟨⟨⟨hd, hab⟩, ht⟩, hvK⟩, hs⟩, hc⟩, hvq⟩, hpos⟩
  obtain ⟨hT', hv⟩ := hdom _ hd
  dsimp only at *
  exact ⟨⟨hab, ht, hvK, by linarith, by linarith, hvq, by linarith⟩, hv, hT'⟩

/-- Mode domains contain the common clock and speed bounds. -/
private theorem modeDomain_motion (params : Parameters) (mode : AirBrakeMode)
    (st : MotionState) (h : modeDomain params mode st) :
    st.2.2.2 ≤ params.T ∧ 0 ≤ st.2.1 := by
  obtain ⟨p, v, ab, t⟩ := st
  exact h.1

/-- The motion domain contains the clock and speed bounds. -/
private theorem motionDomain_facts (params : Parameters)
    (st : MotionState) (h : motionDomain params st) :
    st.2.2.2 ≤ params.T ∧ 0 ≤ st.2.1 := by
  obtain ⟨p, v, ab, t⟩ := st
  exact h

private theorem air_mode_braking (params : Parameters) (track : Track) (e : ℝ)
    (mode : AirBrakeMode) (hB : Bounds params track) :
    Ensures (evolve (motionODE params track (-params.bmax) params.mp) (modeDomain params mode))
      (fun st : MotionState => st.2.2.1 ≤ 0 ∧
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0)
      (fun st : MotionState => 0 ≤ st.2.1 ∧ st.2.2.1 ≤ 0 ∧
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0) := by
  cases mode with
  | saturated =>
    exact air_saturated_braking params track e _ hB (fun ⟨_, _, _, _⟩ h => ⟨h.1.2, h.2⟩)
  | saturationFirst =>
    exact air_ramp_braking params track e _ hB (fun ⟨_, _, _, _⟩ h => ⟨h.1.2, h.2.1⟩)
  | stopFirst =>
    exact air_ramp_braking params track e _ hB (fun ⟨_, _, _, _⟩ h => ⟨h.1.2, h.2.1⟩)

private theorem split_braking (params : Parameters) (track : Track) (e : ℝ)
    (hB : Bounds params track) (train : Train) (hal : train.al = -params.bmax)
    (hmb : train.mb = params.mp) (hinv : AirInvariant params e train) :
    ∀ res ∈ SetM.run (splitDynamics params track train), AirInvariant params e res := by
  intro res hres
  apply SetM.of_wp_run_mem hres
  unfold splitDynamics
  vcgen (errorOnMissingSpec := false) invariants
  | inv1 => fun _ _ s => s.al = -params.bmax ∧ s.mb = params.mp ∧ AirInvariant params e s
  all_goals simp_all only [SetM.wp_pure, binderNameHint, true_and]
  rename_i state hstate
  exact air_mode_braking params track e mode hB _ ⟨hstate.2.2.2.1, hstate.2.2.2.2⟩

private theorem split_free_bounds (params : Parameters) (track : Track)
    (hT : TrackBounds params track) (c q : ℝ) (train : Train) (hal : train.al ≤ params.amax)
    (hq : 0 ≤ q) (hqc : q ≤ c) (hab : train.ab = 0) (hmb : train.mb = 0)
    (ht : train.t = 0) (hv : 0 ≤ train.v)
    (hacc : ∀ p v, train.v ≤ v → track.slope p ≤ upperSlope params track train.p train.v →
      track.curve p ≤ upperCurve params track train.p train.v →
        acceleration params track train.al p v ≤ q) :
    ∀ res ∈ SetM.run (splitDynamics params track train),
      res.ab = 0 ∧ 0 ≤ res.v ∧ res.v ≤ train.v + q * params.T ∧
        res.p ≤ train.p + train.v * params.T + c / 2 * params.T ^ 2 := by
  have hT0 : 0 ≤ params.T := hT.1.2.2.2.2.2.1.le
  intro res hres
  apply SetM.of_wp_run_mem hres
  unfold splitDynamics
  vcgen (errorOnMissingSpec := false) invariants
  | inv1 => fun _ _ s => s.al = train.al ∧ s.mb = 0 ∧
      TrackFree params track q c train.p train.v (s.p, s.v, s.ab, s.t) ∧ 0 ≤ s.v ∧
        s.t ≤ params.T
  all_goals try simp_all only [SetM.wp_pure, binderNameHint, true_and]
  · exact ⟨by simp, by simp⟩
  · rename_i hstate
    exact hstate.2.2.1.1
  · rename_i hstate
    obtain ⟨-, -, -, -, -, hvel, -⟩ := hstate.2.2.1
    exact hvel.trans (by gcongr; exact hstate.2.2.2.2)
  · rename_i hstate
    obtain ⟨-, ht₀, -, -, -, -, hpos⟩ := hstate.2.2.1
    have hc : 0 ≤ c := hq.trans hqc
    exact hpos.trans (by gcongr <;> exact hstate.2.2.2.2)
  · rename_i state hstate
    exact track_free params track hT train.al q c train.p train.v (modeDomain params mode)
      (modeDomain_motion params mode) hv hal hq hqc hacc _ hstate.2.2.1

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

private theorem trainProg_invariant (params : Parameters) (stopDist : Train → ℝ) (e : ℝ)
    (dyn : Train → SetM Train) (inv : Train → Prop)
    (hstep : ∀ train, inv train → ∀ controlled ∈ SetM.run (control params stopDist e train),
      ∀ res ∈ SetM.run (dyn controlled), inv res) :
    ∀ train, inv train →
      ∀ res ∈ SetM.run (trainProg params stopDist e dyn train), inv res := by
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

/--
One control cycle has two outcomes: free driving from a state that passes the stopping
test, with released air brakes, clock zero and an acceleration in `[-bmax, amax)`; or
braking.
-/
private theorem control_cases (params : Parameters) (stopDist : Train → ℝ) (e : ℝ)
    (train controlled : Train)
    (h : controlled ∈ SetM.run (control params stopDist e train)) :
    (stopDist { train with t := 0 } < e - train.p ∧ controlled.p = train.p ∧
        controlled.v = train.v ∧ controlled.ab = 0 ∧ controlled.mb = 0 ∧ controlled.t = 0 ∧
        -params.bmax ≤ controlled.al ∧ controlled.al < params.amax ∧
        controlled.ab0 = train.ab0) ∨
      controlled = { train with t := 0, al := -params.bmax, mb := params.mp } := by
  simp only [control, mem_run_bind, mem_run_choose, true_and] at h
  obtain ⟨free, hfree⟩ := h
  cases free with
  | false => right; simpa using hfree
  | true =>
    left
    by_cases htest : stopDist { train with t := 0 } < e - train.p
    · simp only [↓reduceIte, htest, bind_pure_comp, mem_run_bind, mem_run_choose,
        true_and] at hfree
      obtain ⟨al, hal⟩ := hfree
      by_cases hrange : -params.bmax ≤ al ∧ al < params.amax
      · simp only [hrange, and_self, ↓reduceIte, mem_run_pure] at hal
        subst hal
        exact ⟨htest, rfl, rfl, rfl, rfl, rfl, hrange.1, hrange.2, rfl⟩
      · simp only [hrange, ↓reduceIte] at hal
        exact absurd hal (by simp [SetM.run, Functor.map, abort])
    · simp [htest] at hfree

/-- A run of the Model 2 dynamics is an evolution of the motion ODE from the train's state. -/
private theorem mem_dynamics (params : Parameters) (track : Track) (train res : Train)
    (h : res ∈ SetM.run (dynamics params track train)) :
    ∃ st ∈ SetM.run (evolve (motionODE params track train.al train.mb) (motionDomain params)
        (train.p, train.v, train.ab, train.t)),
      res.p = st.1 ∧ res.v = st.2.1 ∧ res.ab = st.2.2.1 := by
  simp only [dynamics, mem_run_bind, mem_run_pure] at h
  obtain ⟨⟨p, v, ab, t⟩, hst, rfl⟩ := h
  exact ⟨_, hst, rfl, rfl, rfl⟩

private theorem conservative_step (params : Parameters) (track : Track) (e : ℝ)
    (stopDist : Train → ℝ) (hB : Bounds params track)
    (hfree : ∀ s : Train, 0 ≤ s.v → stopDist s < e - s.p → ∀ al, al < params.amax →
      Ensures (evolve (motionODE params track al 0) (motionDomain params))
        (fun st : MotionState => st = (s.p, s.v, 0, 0))
        (fun st : MotionState => 0 ≤ st.2.1 ∧ st.2.2.1 ≤ 0 ∧
          st.2.1 ^ 2 + 2 * (params.bmax - params.ms) * (st.1 - e) < 0))
    (train : Train) (hinv : ConservativeInvariant params e train) :
    ∀ controlled ∈ SetM.run (control params stopDist e train),
      ∀ res ∈ SetM.run (dynamics params track controlled),
        ConservativeInvariant params e res := by
  intro controlled hcontrolled res hres
  obtain ⟨st, hst, hp, hv, hab⟩ := mem_dynamics params track controlled res hres
  rcases control_cases params stopDist e train controlled hcontrolled with
    ⟨htest, hcp, hcv, hcab, hcmb, hct, -, hal, -⟩ | rfl
  · rw [hcp, hcv, hcab, hcmb, hct] at hst
    obtain ⟨h1, h2, h3⟩ :=
      hfree { train with t := 0 } hinv.1 htest controlled.al hal _ rfl st hst
    exact ⟨hv ▸ h1, hab ▸ h2, by rw [hv, hp]; exact h3⟩
  · obtain ⟨h1, h2, h3⟩ :=
      conservative_braking params track e hB _ ⟨hinv.2.1, hinv.2.2⟩ st hst
    exact ⟨hv ▸ h1, hab ▸ h2, by rw [hv, hp]; exact h3⟩

/--
From a state that passes the free-driving test, the acceleration is at most `q` while the
speed is at least the current one and slope and curve stay below `upperSlope` and
`upperCurve`, and the margin covers driving with `q` and `c`, then braking with air brakes.
-/
private def FreeChoice (params : Parameters) (track : Track) (e : ℝ) (s : Train) : Prop :=
  ∃ c q : ℝ, 0 ≤ q ∧ q ≤ c ∧
    (∀ al, al ≤ params.amax → ∀ p v, s.v ≤ v →
      track.slope p ≤ upperSlope params track s.p s.v →
      track.curve p ≤ upperCurve params track s.p s.v →
        acceleration params track al p v ≤ q) ∧
    s.v * params.T + c / 2 * params.T ^ 2 + brakeDistAir params (s.v + q * params.T) 0 <
      e - s.p

private theorem air_step (params : Parameters) (track : Track) (e : ℝ)
    (stopDist : Train → ℝ) (bookkeeping : Train → ℝ) (hT : TrackBounds params track)
    (hfree : ∀ s : Train, 0 ≤ s.v → stopDist s < e - s.p → FreeChoice params track e s)
    (train : Train) (hinv : AirInvariant params e train) :
    ∀ controlled ∈ SetM.run (control params stopDist e train),
      ∀ res ∈ SetM.run (splitDynamics params track
        { controlled with ab0 := bookkeeping controlled }), AirInvariant params e res := by
  have hB := hT.1
  intro controlled hcontrolled res hres
  rcases control_cases params stopDist e train controlled hcontrolled with
    ⟨htest, hcp, hcv, hcab, hcmb, hct, -, hal, -⟩ | rfl
  · obtain ⟨c, q, hq, hqc, hacc, hmargin⟩ := hfree { train with t := 0 } hinv.1 htest
    have hb := hB.2.2.2.2.2.2.1
    have hm := hB.2.2.2.2.2.2.2.2.1
    have hmax := hB.2.2.2.2.2.2.2.1
    have hT0 := hB.2.2.2.2.2.1.le
    obtain ⟨hab, hv, hvel, hpos⟩ := split_free_bounds params track hT c q
      { controlled with ab0 := bookkeeping controlled } hal.le hq hqc hcab hcmb hct
      (by dsimp only; rw [hcv]; exact hinv.1)
      (by
        intro p v hle hs hc
        dsimp only at hle hs hc ⊢
        rw [hcv] at hle
        rw [hcv, hcp] at hs hc
        exact hacc controlled.al hal.le p v hle hs hc)
      res hres
    dsimp only at hvel hpos
    rw [hcv] at hvel
    rw [hcv, hcp] at hpos
    have hupper : 0 ≤ train.v + q * params.T := add_nonneg hinv.1 (mul_nonneg hq hT0)
    have hD := Braking.air_mono params hb hm hmax hv hupper hvel
    refine ⟨hv, hab.le, ?_⟩
    rw [hab, max_eq_left hmax.le]
    dsimp only at hmargin hD
    linarith
  · let braking : Train := { train with t := 0, al := -params.bmax, mb := params.mp }
    exact split_braking params track e hB { braking with ab0 := bookkeeping braking }
      rfl rfl hinv res hres

private theorem resistance_nonpos (params : Parameters) (track : Track)
    (hB : Bounds params track) (v : ℝ) (hv : 0 ≤ v) : resistance params v ≤ 0 := by
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hB.2.2.1.le hv)
    (mul_nonpos_of_nonpos_of_nonneg hB.2.2.2.1.le (sq_nonneg v))

/-- Below `upperSlope` and `upperCurve`, the acceleration is at most `upperAcceleration`
plus the resistance. -/
private theorem acceleration_le_upper (params : Parameters) (track : Track)
    (al p₀ v₀ p v : ℝ) (hal : al ≤ params.amax)
    (hs : track.slope p ≤ upperSlope params track p₀ v₀)
    (hc : track.curve p ≤ upperCurve params track p₀ v₀) :
    acceleration params track al p v ≤
      upperAcceleration params track p₀ v₀ + resistance params v := by
  dsimp only [acceleration, upperAcceleration]
  linarith

/-- The current slope and curve lie below `upperSlope` and `upperCurve`. -/
private theorem current_le_upper (params : Parameters) (track : Track)
    (hT : TrackBounds params track) (p₀ v₀ : ℝ) (hv₀ : 0 ≤ v₀) :
    track.slope p₀ ≤ upperSlope params track p₀ v₀ ∧
      track.curve p₀ ≤ upperCurve params track p₀ v₀ := by
  obtain ⟨hB, -, -, hh, -, hcc, -, -⟩ := hT
  have hu : 0 ≤ baseUpperVelocity params v₀ := by
    have := hB.1; have := hB.2.2.2.2.1; have := hB.2.2.2.2.2.1
    dsimp [baseUpperVelocity]; positivity
  have hT0 := hB.2.2.2.2.2.1.le
  constructor
  · exact le_min (by nlinarith [mul_nonneg (mul_nonneg hu hh) hT0])
      (abs_le.mp (hB.2.2.2.2.2.2.2.2.2.1 p₀)).2
  · exact le_min (by nlinarith [mul_nonneg (mul_nonneg hu hcc) hT0])
      (hB.2.2.2.2.2.2.2.2.2.2.1 p₀)

/-- `upperAcceleration` is positive: the locomotive beats the steepest slope and curve. -/
private theorem upperAcceleration_pos (params : Parameters) (track : Track)
    (hT : TrackBounds params track) (p₀ v₀ : ℝ) (hv₀ : 0 ≤ v₀) :
    0 < upperAcceleration params track p₀ v₀ := by
  obtain ⟨hB, -, hamc, hh, hmc, hcc, hcurve, -⟩ := hT
  have hms := hB.2.2.2.2.1
  have hu : 0 ≤ baseUpperVelocity params v₀ := by
    have := hB.1; have := hB.2.2.2.2.2.1
    dsimp [baseUpperVelocity]; positivity
  have hT0 := hB.2.2.2.2.2.1.le
  have hs : -params.ms ≤ upperSlope params track p₀ v₀ :=
    le_min (by nlinarith [mul_nonneg (mul_nonneg hu hh) hT0,
      (abs_le.mp (hB.2.2.2.2.2.2.2.2.2.1 p₀)).1]) (by linarith)
  have hc : params.mc ≤ upperCurve params track p₀ v₀ :=
    le_min (by nlinarith [mul_nonneg (mul_nonneg hu hcc) hT0, hcurve p₀]) hmc
  dsimp only [upperAcceleration]
  linarith

private theorem air_free_choice (params : Parameters) (track : Track) (e : ℝ)
    (hT : TrackBounds params track) (s : Train) (hv : 0 ≤ s.v)
    (hsafe : stopDistAir params track s.p s.v < e - s.p) : FreeChoice params track e s := by
  have hc := upperAcceleration_pos params track hT s.p s.v hv
  refine ⟨upperAcceleration params track s.p s.v, upperAcceleration params track s.p s.v,
    hc.le, le_rfl, ?_, ?_⟩
  · intro al hal p v hle hs hcv
    have h := acceleration_le_upper params track al s.p s.v p v hal hs hcv
    have hR := resistance_nonpos params track hT.1 v (hv.trans hle)
    linarith
  · simpa only [stopDistAir, upperDistance, upperVelocity] using hsafe

private theorem taylor_free_choice (params : Parameters) (track : Track) (e : ℝ)
    (hT : TrackBounds params track) (s : Train) (hv : 0 ≤ s.v)
    (hsafe : stopDistGuardedTaylor params track s.p s.v < e - s.p) :
    FreeChoice params track e s := by
  unfold stopDistGuardedTaylor at hsafe
  split_ifs at hsafe with hpositive
  · rcases min_lt_iff.mp hsafe with hair | htaylor
    · exact air_free_choice params track e hT s hv hair
    · let c := upperAcceleration params track s.p s.v
      let q := c + resistance params s.v
      obtain ⟨hs₀, hc₀⟩ := current_le_upper params track hT s.p s.v hv
      have hq : 0 ≤ q := by
        have h := acceleration_le_upper params track params.amax s.p s.v s.p s.v le_rfl hs₀ hc₀
        dsimp only [q, c]
        linarith
      have hqc : q ≤ c := by
        have hR := resistance_nonpos params track hT.1 s.v hv
        dsimp only [q]; linarith
      refine ⟨c, q, hq, hqc, ?_, ?_⟩
      · intro al hal p v hle hs hcv
        have hsq : s.v ^ 2 ≤ v ^ 2 := by nlinarith
        have hR : resistance params v ≤ resistance params s.v :=
          add_le_add (mul_le_mul_of_nonpos_left hle hT.1.2.2.1.le)
            (mul_le_mul_of_nonpos_left hsq hT.1.2.2.2.1.le)
        have h := acceleration_le_upper params track al s.p s.v p v hal hs hcv
        dsimp only [q, c]
        linarith
      · simpa only [stopDistTaylor, upperDistance, taylorVelocity] using htaylor
  · exact air_free_choice params track e hT s hv hsafe

/--
Free driving under the slope-and-curve test keeps the conservative braking margin: the
motion stays within `upperDistance`, and its speed within `upperVelocity`.
-/
private theorem slope_free (params : Parameters) (track : Track) (e : ℝ)
    (hT : TrackBounds params track) (al p₀ v₀ : ℝ) (hal : al ≤ params.amax)
    (hv₀ : 0 ≤ v₀)
    (hguard : stopDistSlope params track p₀ v₀ < e - p₀) :
    Ensures (evolve (motionODE params track al 0) (motionDomain params))
      (fun st : MotionState => st = (p₀, v₀, 0, 0))
      (fun st : MotionState => 0 ≤ st.2.1 ∧ st.2.2.1 ≤ 0 ∧
        st.2.1 ^ 2 + 2 * (params.bmax - params.ms) * (st.1 - e) < 0) := by
  intro st hst final hfinal
  subst hst
  have hB := hT.1
  have hb := hB.2.2.2.2.2.2.1
  set c := upperAcceleration params track p₀ v₀ with hc_def
  have hc := upperAcceleration_pos params track hT p₀ v₀ hv₀
  obtain ⟨⟨ha, ht, -, -, -, hvel, hpos⟩, hv, hTle⟩ :=
    track_free params track hT al c c p₀ v₀ (motionDomain params)
      (motionDomain_facts params) hv₀ hal hc.le le_rfl
      (by
        intro p v hle hs hcv
        have h := acceleration_le_upper params track al p₀ v₀ p v hal hs hcv
        have hR := resistance_nonpos params track hB v (hv₀.trans hle)
        linarith)
      _ (trackFree_start params track c c p₀ v₀) final hfinal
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
    simp only [stopDistSlope, upperDistance, upperVelocity, brakeDistConservative,
      ← hc_def] at hguard
    linarith)
  exact ⟨hv, ha.le, by nlinarith⟩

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
    (fun train => stopDistConservative params train.v) e (dynamics params track)
    (ConservativeInvariant params e)
    (conservative_step params track e _ hB
      (fun s hv htest al hal => conservative_free params track e al
        (params.amax + params.ms) s.p s.v hB hv hc
        (by
          intro p v hv
          have ha := acceleration_le params track hB al p v 0 hv le_rfl
          have hmax : max (0 : ℝ) params.abmax = 0 := max_eq_left hB.2.2.2.2.2.2.2.1.le
          simp only [hmax, add_zero] at ha
          linarith)
        htest)) train hinv res hrun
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
  have hinv : ConservativeInvariant params e train := by
    rcases hinit with ⟨hv, ha, _, hmargin⟩
    have hd : 0 < 2 * (params.bmax - params.ms) := by positivity
    have hm := (div_lt_iff₀ hd).mp hmargin
    exact ⟨hv, ha.le, by nlinarith⟩
  have hfinal := trainProg_invariant params
    (fun train => stopDistSlope params track train.p train.v) e (dynamics params track)
    (ConservativeInvariant params e)
    (conservative_step params track e _ hB
      (fun s hv htest al hal => slope_free params track e hT al s.p s.v hal.le hv htest))
    train hinv res hrun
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
    (fun train => stopDistAir params track train.p train.v) e
    (fun train => splitDynamics params track { train with ab0 := train.ab })
    (AirInvariant params e)
    (air_step params track e _ (fun train => train.ab) hT
      (fun s hv htest => air_free_choice params track e hT s hv htest))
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
  exact trainProg_invariant params
    (fun train => stopDistGuardedTaylor params track train.p train.v) e
    (fun train => splitDynamics params track { train with ab0 := train.ab0 })
    (AirInvariant params e)
    (air_step params track e _ (fun train => train.ab0) hT
      (fun s hv htest => taylor_free_choice params track e hT s hv htest))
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
