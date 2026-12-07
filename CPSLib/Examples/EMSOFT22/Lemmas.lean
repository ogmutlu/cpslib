import CPSLib.Examples.EMSOFT22.Defs
import CPSLib.Stdlib.Helpers
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Verified Train Controllers (EMSOFT22): shared lemmas

Facts about the stopping distances and the track bounds of `CPSLib.Examples.EMSOFT22.Defs`
that both proofs use, `Direct/Proof.lean` and `Structured/Proof.lean`. None of them mentions a
model of the train's motion: they are about numbers, the track maps, and real functions of time.

- `Braking`: the air-brake-aware braking distance `brakeDistAir` is nonnegative, monotone in the
  speed, and its derivative along a braking motion is at most `-v` (`Braking.air_deriv`,
  `Braking.air_facts`). This is what keeps the air-brake margin while braking.
- Acceleration bounds: under `Bounds` the acceleration is at most `al + ms`
  (`acceleration_base_le`, `acceleration_le`), and below `upperSlope` and `upperCurve` it is at
  most `upperAcceleration` plus the resistance (`acceleration_le_upper`).
- Track bounds: a gradual track rises by at most its rate times the distance travelled
  (`rise_le_of_gradual`), so slope and curve stay below `upperSlope` and `upperCurve` within a
  period (`slope_le_upper`, `curve_le_upper`).
- Speed bounds: a function whose derivative is at most `q` whenever it is at least `v₀` stays
  below `v₀ + q * t` (`tangent_bound`).
- Free driving: the conservative margin after driving with bounded acceleration
  (`conservative_of_bounds`), and what the air-brake and Taylor tests leave to free driving
  (`FreeChoice`, `air_free_choice`, `taylor_free_choice`).
-/

open CPSLib

open scoped Topology

namespace EMSOFT22

noncomputable section

/-! ## Braking distances -/

namespace Braking

/-- While the air brakes build up, the train stops at `buildupStoppingTime`, which is
nonnegative, and the deceleration there is still positive. -/
theorem ramp_facts (params : Parameters) (v ab : ℝ)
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

/-- `brakeDistAir` with the buildup phase lasting `t`. -/
def airFormula (params : Parameters) (v ab t : ℝ) : ℝ :=
  let b := params.bmax - params.ms - ab
  let vf := v - b * t + params.mp / 2 * t ^ 2
  v * t - b / 2 * t ^ 2 + params.mp / 6 * t ^ 3 +
    vf ^ 2 / (2 * (params.bmax - params.ms - params.abmax))

/-- The derivative of `airFormula` along functions `v`, `ab` and `τ`. -/
theorem airFormula_deriv (params : Parameters)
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

/-- The derivative of `brakeDistAir` along functions `v` and `ab`. Both branches of
`buildupTime` give the same derivative, so it exists also where they meet. -/
theorem air_deriv (params : Parameters)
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

/-- The partial derivative of `brakeDistAir` in the speed. -/
def speedGradient (params : Parameters) (v ab : ℝ) : ℝ :=
  let t := buildupTime params v ab
  let vf := v - (params.bmax - params.ms - ab) * t + params.mp / 2 * t ^ 2
  t + vf / (params.bmax - params.ms - params.abmax)

/-- The partial derivative of `brakeDistAir` in the air-brake acceleration. -/
def airGradient (params : Parameters) (v ab : ℝ) : ℝ :=
  let t := buildupTime params v ab
  let vf := v - (params.bmax - params.ms - ab) * t + params.mp / 2 * t ^ 2
  t ^ 2 / 2 + vf * t / (params.bmax - params.ms - params.abmax)

/-- While the air brakes build up, `brakeDistAir` is nonnegative and increases with the
speed, and braking with deceleration `bmax - ms - ab` and buildup rate `mp` changes it at the
rate `-v`: the braking distance shrinks as fast as the train approaches `e`. -/
theorem air_facts (params : Parameters) (v ab : ℝ)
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

/-- With saturated air brakes, `brakeDistAir` is the braking distance of constant
deceleration `bmax - ms - abmax`. -/
theorem air_saturated (params : Parameters) (v : ℝ)
    (hb : 0 < params.bmax - params.ms) (hm : params.mp < 0)
    (hmax : params.abmax < 0) (hv : 0 ≤ v) :
    brakeDistAir params v params.abmax =
      v ^ 2 / (2 * (params.bmax - params.ms - params.abmax)) := by
  have hr := (ramp_facts params v params.abmax hb hm hv hmax.le).1
  simp [brakeDistAir, buildupTime, saturationTime, min_eq_left hr]

/-- From released air brakes, `brakeDistAir` increases with the speed. -/
theorem air_mono (params : Parameters)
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

/-- Under `Bounds`, the acceleration of a forward-moving train is at most `al + ms`. -/
theorem acceleration_base_le (params : Parameters) (track : Track)
    (hB : Bounds params track) (al p v : ℝ) (hv : 0 ≤ v) :
    acceleration params track al p v ≤ al + params.ms := by
  rcases hB with ⟨_, _, h1, h2, _, _, _, _, _, hs, hc⟩
  have hs' := (abs_le.mp (hs p)).2
  have hr1 := mul_nonpos_of_nonpos_of_nonneg h1.le hv
  have hr2 := mul_nonpos_of_nonpos_of_nonneg h2.le (sq_nonneg v)
  dsimp [acceleration, resistance]
  linarith [hc p]

/-- Under `Bounds`, the acceleration with air brakes `ab ≤ 0` is at most `al + ms`. -/
theorem acceleration_le (params : Parameters) (track : Track)
    (hB : Bounds params track) (al p v ab : ℝ) (hv : 0 ≤ v) (ha : ab ≤ 0) :
    acceleration params track (al + max ab params.abmax) p v ≤ al + params.ms := by
  rcases hB with ⟨_, _, h1, h2, _, _, _, hab, _, hs, hc⟩
  have hmax := max_le ha hab.le
  have hs' := (abs_le.mp (hs p)).2
  have hr1 := mul_nonpos_of_nonpos_of_nonneg h1.le hv
  have hr2 := mul_nonpos_of_nonpos_of_nonneg h2.le (sq_nonneg v)
  dsimp [acceleration, resistance]
  linarith [hc p]

/-- Under `Bounds`, the Davis resistance of a forward-moving train decelerates. -/
theorem resistance_nonpos (params : Parameters) (track : Track)
    (hB : Bounds params track) (v : ℝ) (hv : 0 ≤ v) : resistance params v ≤ 0 := by
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hB.2.2.1.le hv)
    (mul_nonpos_of_nonpos_of_nonneg hB.2.2.2.1.le (sq_nonneg v))

/-- A function that starts below `v₀ + q * t₀`, and whose derivative is at most `q` wherever
it is at least `v₀`, stays below `v₀ + q * (t₀ + t)`. -/
theorem tangent_bound {f f' : ℝ → ℝ} {duration v₀ q t₀ : ℝ}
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

/--
A track map that changes by at most `k` per unit length rises by at most `k * u * t` while the
train is at most `u * t` ahead of `p₀`. No derivative of the map is involved.
-/
theorem rise_le_of_gradual (g : ℝ → ℝ) (k u t p₀ p : ℝ)
    (hg : ∀ x y, |g x - g y| ≤ k * |x - y|) (hk : 0 ≤ k) (hBehind : p₀ ≤ p)
    (hAhead : p ≤ p₀ + u * t) :
    g p ≤ g p₀ + k * u * t := by
  have h := (le_abs_self _).trans (hg p p₀)
  rw [abs_of_nonneg (sub_nonneg.mpr hBehind)] at h
  have hk' := mul_le_mul_of_nonneg_left (show p - p₀ ≤ u * t by linarith) hk
  linarith

/-- A slope that has risen by at most `hmax * u * t` within one period is below `upperSlope`. -/
theorem slope_le_upper (params : Parameters) (track : Track) (hB : Bounds params track)
    (p₀ v₀ p t : ℝ) (hk : 0 ≤ params.hmax * baseUpperVelocity params v₀)
    (ht : t ≤ params.T)
    (hs : track.slope p ≤
      track.slope p₀ + params.hmax * baseUpperVelocity params v₀ * t) :
    track.slope p ≤ upperSlope params track p₀ v₀ := by
  apply le_min
  · nlinarith [mul_nonneg hk (sub_nonneg.mpr ht)]
  · exact (abs_le.mp (hB.2.2.2.2.2.2.2.2.2.1 p)).2

/-- A curve acceleration that has risen by at most `ccft * u * t` is below `upperCurve`. -/
theorem curve_le_upper (params : Parameters) (track : Track) (hB : Bounds params track)
    (p₀ v₀ p t : ℝ) (hk : 0 ≤ params.ccft * baseUpperVelocity params v₀)
    (ht : t ≤ params.T)
    (hc : track.curve p ≤
      track.curve p₀ + params.ccft * baseUpperVelocity params v₀ * t) :
    track.curve p ≤ upperCurve params track p₀ v₀ := by
  apply le_min
  · nlinarith [mul_nonneg hk (sub_nonneg.mpr ht)]
  · exact hB.2.2.2.2.2.2.2.2.2.2 p

/-- Below `upperSlope` and `upperCurve`, the acceleration is at most `upperAcceleration`
plus the resistance. -/
theorem acceleration_le_upper (params : Parameters) (track : Track)
    (al p₀ v₀ p v : ℝ) (hal : al ≤ params.amax)
    (hs : track.slope p ≤ upperSlope params track p₀ v₀)
    (hc : track.curve p ≤ upperCurve params track p₀ v₀) :
    acceleration params track al p v ≤
      upperAcceleration params track p₀ v₀ + resistance params v := by
  dsimp only [acceleration, upperAcceleration]
  linarith

/-- The current slope and curve lie below `upperSlope` and `upperCurve`. -/
theorem current_le_upper (params : Parameters) (track : Track)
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
      (hB.2.2.2.2.2.2.2.2.2.2 p₀)

/-- `upperAcceleration` is positive: the locomotive beats the steepest slope and curve. -/
theorem upperAcceleration_pos (params : Parameters) (track : Track)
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
/-- The conservative margin at the end of a free-driving flow, from the bounds of `free_bounds`
and a stopping test for acceleration `c`. -/
theorem conservative_of_bounds (params : Parameters) (hb : 0 < params.bmax - params.ms)
    (e c p₀ v₀ p v t : ℝ) (hv₀ : 0 ≤ v₀) (hc : 0 ≤ c)
    (hguard : v₀ * params.T + c / 2 * params.T ^ 2 +
      brakeDistConservative params (v₀ + c * params.T) < e - p₀)
    (ht₀ : 0 ≤ t) (ht : t ≤ params.T) (hv : 0 ≤ v) (hvel : v ≤ v₀ + c * t)
    (hpos : p ≤ p₀ + v₀ * t + c / 2 * t ^ 2) :
    v ^ 2 + 2 * (params.bmax - params.ms) * (p - e) < 0 := by
  have hp : p ≤ p₀ + v₀ * params.T + c / 2 * params.T ^ 2 := by
    calc
      p ≤ p₀ + v₀ * t + c / 2 * t ^ 2 := hpos
      _ ≤ p₀ + v₀ * params.T + c / 2 * params.T ^ 2 := by gcongr
  have hv' : v ≤ v₀ + c * params.T := by
    calc
      v ≤ v₀ + c * t := hvel
      _ ≤ v₀ + c * params.T := by gcongr
  have hsq : v ^ 2 ≤ (v₀ + c * params.T) ^ 2 := by nlinarith
  have hd : 0 < 2 * (params.bmax - params.ms) := by positivity
  have hg := (div_lt_iff₀ hd).mp (show
      (v₀ + c * params.T) ^ 2 / (2 * (params.bmax - params.ms)) <
        e - p₀ - (v₀ * params.T + c / 2 * params.T ^ 2) by
    dsimp [brakeDistConservative] at hguard
    linarith)
  nlinarith

/-- From `(p₀, v₀)`, the acceleration is at most `q` while the speed is at least `v₀` and slope
and curve stay below `upperSlope` and `upperCurve`, and the margin covers driving with `q` and
`c`, then braking with air brakes. -/
def FreeChoice (params : Parameters) (track : Track) (e p₀ v₀ : ℝ) : Prop :=
  ∃ c q : ℝ, 0 ≤ q ∧ q ≤ c ∧
    (∀ al, al ≤ params.amax → ∀ p v, v₀ ≤ v →
      track.slope p ≤ upperSlope params track p₀ v₀ →
      track.curve p ≤ upperCurve params track p₀ v₀ →
        acceleration params track al p v ≤ q) ∧
    v₀ * params.T + c / 2 * params.T ^ 2 + brakeDistAir params (v₀ + q * params.T) 0 < e - p₀

/-- The air-brake test leaves a free choice, with `upperAcceleration` for `c` and `q`. -/
theorem air_free_choice (params : Parameters) (track : Track) (e : ℝ)
    (hT : TrackBounds params track) (p v : ℝ) (hv : 0 ≤ v)
    (hsafe : stopDistAir params track p v < e - p) : FreeChoice params track e p v := by
  have hc := upperAcceleration_pos params track hT p v hv
  refine ⟨upperAcceleration params track p v, upperAcceleration params track p v,
    hc.le, le_rfl, ?_, ?_⟩
  · intro al hal p' v' hle hs hcv
    have h := acceleration_le_upper params track al p v p' v' hal hs hcv
    have hR := resistance_nonpos params track hT.1 v' (hv.trans hle)
    linarith
  · simpa only [stopDistAir, upperDistance, upperVelocity] using hsafe

/-- The guarded Taylor test leaves a free choice: with the Taylor estimate, `q` is
`upperAcceleration` plus the resistance at the current speed, since resistance only grows
while the train speeds up. -/
theorem taylor_free_choice (params : Parameters) (track : Track) (e : ℝ)
    (hT : TrackBounds params track) (p v : ℝ) (hv : 0 ≤ v)
    (hsafe : stopDistGuardedTaylor params track p v < e - p) :
    FreeChoice params track e p v := by
  unfold stopDistGuardedTaylor at hsafe
  split_ifs at hsafe with hpositive
  · rcases min_lt_iff.mp hsafe with hair | htaylor
    · exact air_free_choice params track e hT p v hv hair
    · let c := upperAcceleration params track p v
      let q := c + resistance params v
      obtain ⟨hs₀, hc₀⟩ := current_le_upper params track hT p v hv
      have hq : 0 ≤ q := by
        have h := acceleration_le_upper params track params.amax p v p v le_rfl hs₀ hc₀
        dsimp only [q, c]
        linarith
      have hqc : q ≤ c := by
        have hR := resistance_nonpos params track hT.1 v hv
        dsimp only [q]
        linarith
      refine ⟨c, q, hq, hqc, ?_, ?_⟩
      · intro al hal p' v' hle hs hcv
        have hsq : v ^ 2 ≤ v' ^ 2 := by nlinarith
        have hR : resistance params v' ≤ resistance params v :=
          add_le_add (mul_le_mul_of_nonpos_left hle hT.1.2.2.1.le)
            (mul_le_mul_of_nonpos_left hsq hT.1.2.2.2.1.le)
        have h := acceleration_le_upper params track al p v p' v' hal hs hcv
        dsimp only [q, c]
        linarith
      · simpa only [stopDistTaylor, upperDistance, taylorVelocity] using htaylor
  · exact air_free_choice params track e hT p v hv hsafe
end

end EMSOFT22
