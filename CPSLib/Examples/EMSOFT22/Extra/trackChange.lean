import CPSLib.Examples.EMSOFT22.Direct.Proof
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The track-change assumption of EMSOFT22, derived

The paper derives its track-change premise, Eq. (9), by hand in Sections V-A and V-B and checks
only what follows from it in KeYmaera X. `TrackBounds` in `Defs.lean` states the premise
per unit length, without derivatives (`GradualTrack`): slope and curve at two positions differ
by at most `hmax` and `ccft` times their distance. This file relates it to Eq. (9) and checks
the derivation of the bound on curves.

- Section V-A: Eq. (9) bounds the change per unit time at speed `x'` (`LimitedTrackChange`).
  `GradualTrack` implies it (`limitedTrackChange_of_gradual`), and for differentiable track
  maps the two are the same (`limitedTrackChange_iff_gradual`). The paper's step is the chain
  rule with `p' = v`. dL has no derivative with respect to the position, only the differential
  along the motion, which is why Eq. (9) carries `x'`.
- Eq. (9) as printed quantifies over all `x'`, negative ones too. Then slope and curve are the
  same everywhere on the track (`constant_of_printed`). A hilly track satisfies `GradualTrack`
  and is not constant (`hills_gradual`, `hills_not_constant`).
- Section V-B: the curve acceleration is the curvature averaged over the train (footnote 2),
  so while the train moves only the curvature entering at the head and leaving at the tail
  changes it. The paper argues this over a small period `dt`. Here the averaged curve
  acceleration is an integral (`averagedCurve`). For a continuous curvature its derivative
  follows from the fundamental theorem of calculus (`hasDerivAt_averagedCurve`). For any
  curvature between `0` and `maxCurvature` it changes by at most `coeff * maxCurvature / len`
  per unit length (`averagedCurve_gradual`), so the track is a `GradualTrack`
  (`gradual_of_averagedCurve`).
- The worst case of Section V-B, a straight track running into the tightest curve, has a
  curvature that jumps (`straightThenArc`). Its averaged curve acceleration has corners where
  the head and the tail pass the jump, so it is not smooth, as dL would require of a track map.
  The level track with this curve (`curveEntry`) still satisfies `TrackBounds` for the
  parameters of a straight level track, if `mc` and `ccft` cover the curve
  (`curveEntry_trackBounds`), so the safety theorems apply to it (`curveEntry_taylor_safe`, for
  `Direct.taylor_safe`).

Not covered: the error of footnote 2, from measuring curvature over a 100 ft arc.
-/

open CPSLib

namespace EMSOFT22.TrackChange

noncomputable section

/-! ## Section V-A: Eq. (9) is the bound per unit length -/

/-- Eq. (9) in the form dL can write, with the speed `x'` nonnegative: while the train moves at
speed `x'`, slope and curve change at a rate of at most `hmax * x'` and `ccft * x'`. In dL, the
differential `(slope(x))'` of a smooth map is `deriv slope x * x'`. -/
def LimitedTrackChange (params : Parameters) (track : Track) : Prop :=
  (∀ x' x : ℝ, 0 ≤ x' → |deriv track.slope x * x'| ≤ params.hmax * x') ∧
    (∀ x' x : ℝ, 0 ≤ x' → |deriv track.curve x * x'| ≤ params.ccft * x')

/-- A map that changes by at most `k` per unit length has a derivative of at most `k`, where it
has one, and `0 ≤ k` otherwise. -/
private theorem abs_deriv_le_of_gradual (g : ℝ → ℝ) (k : ℝ)
    (hg : ∀ x y, |g x - g y| ≤ k * |x - y|) (x : ℝ) : |deriv g x| ≤ k := by
  have hk : 0 ≤ k := by
    have h := (abs_nonneg _).trans (hg (x + 1) x)
    simpa using h
  have h := norm_deriv_le_of_lip' (f := g) (x₀ := x) hk
    (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hg y x)
  simpa [Real.norm_eq_abs] using h

/-- The mean value theorem: a differentiable map whose derivative is at most `k` changes by at
most `k` per unit length. -/
private theorem gradual_of_abs_deriv_le (g : ℝ → ℝ) (k : ℝ) (hDiff : Differentiable ℝ g)
    (hBound : ∀ x, |deriv g x| ≤ k) : ∀ x y, |g x - g y| ≤ k * |x - y| := by
  intro x y
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (C := k) (s := Set.univ)
    (fun z _ => hDiff z) (fun z _ => by simpa [Real.norm_eq_abs] using hBound z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

/-- The chain-rule step of Section V-A: the bound per unit length gives the bound per unit time
of Eq. (9), for every nonnegative speed `x'`. -/
theorem limitedTrackChange_of_gradual (params : Parameters) (track : Track)
    (hGradual : GradualTrack params track) : LimitedTrackChange params track := by
  obtain ⟨hSlope, hCurve⟩ := hGradual
  refine ⟨fun x' x hx' => ?_, fun x' x hx' => ?_⟩
  · rw [abs_mul, abs_of_nonneg hx']
    exact mul_le_mul_of_nonneg_right (abs_deriv_le_of_gradual _ _ hSlope x) hx'
  · rw [abs_mul, abs_of_nonneg hx']
    exact mul_le_mul_of_nonneg_right (abs_deriv_le_of_gradual _ _ hCurve x) hx'

/-- For differentiable track maps the two forms say the same: Eq. (9) at speed `x' = 1` bounds
the derivative, and the mean value theorem turns that into the bound per unit length. -/
theorem limitedTrackChange_iff_gradual (params : Parameters) (track : Track)
    (hDiff : Differentiable ℝ track.slope ∧ Differentiable ℝ track.curve) :
    LimitedTrackChange params track ↔ GradualTrack params track := by
  refine ⟨fun ⟨hSlope, hCurve⟩ => ⟨?_, ?_⟩, limitedTrackChange_of_gradual params track⟩
  · exact gradual_of_abs_deriv_le _ _ hDiff.1 fun x => by
      simpa using hSlope 1 x zero_le_one
  · exact gradual_of_abs_deriv_le _ _ hDiff.2 fun x => by
      simpa using hCurve 1 x zero_le_one

/-! ## Eq. (9) as printed allows only constant tracks -/

/-- Eq. (9) as printed in the paper and written in the KYX artifact: for all `x'`, negative ones
too. -/
def PrintedTrackChange (params : Parameters) (track : Track) : Prop :=
  (∀ x' x : ℝ, |deriv track.slope x * x'| ≤ params.hmax * x') ∧
    (∀ x' x : ℝ, |deriv track.curve x * x'| ≤ params.ccft * x')

/-- With `x' = 1` and `x' = -1`, the printed premise bounds the derivative by a number and by
its negation. -/
private theorem deriv_eq_zero_of_printed (g : ℝ → ℝ) (bound : ℝ)
    (h : ∀ x' x : ℝ, |deriv g x * x'| ≤ bound * x') (x : ℝ) : deriv g x = 0 := by
  have hPos := h 1 x
  have hNeg := h (-1) x
  simp only [mul_one, mul_neg, abs_neg] at hPos hNeg
  exact abs_nonpos_iff.mp (by linarith)

/-- Under Eq. (9) as printed, differentiable slope and curve maps are the same everywhere on
the track. dL interprets the KYX artifact's track maps as smooth, so they are differentiable. -/
theorem constant_of_printed (params : Parameters) (track : Track)
    (hDiff : Differentiable ℝ track.slope ∧ Differentiable ℝ track.curve)
    (hPrinted : PrintedTrackChange params track) :
    (∀ x y, track.slope x = track.slope y) ∧ (∀ x y, track.curve x = track.curve y) := by
  obtain ⟨hSlope, hCurve⟩ := hPrinted
  exact ⟨is_const_of_deriv_eq_zero hDiff.1
      (deriv_eq_zero_of_printed track.slope params.hmax hSlope),
    is_const_of_deriv_eq_zero hDiff.2
      (deriv_eq_zero_of_printed track.curve params.ccft hCurve)⟩

/-! ## A track that is not constant satisfies the corrected premise -/

/-- A hilly track without curves: the slope acceleration swings between `-ms` and `ms`. -/
def hills (ms : ℝ) : Track where
  slope p := ms * Real.sin p
  curve _ := 0

/-- The hills change gradually if `hmax` is at least the steepest slope `ms`. -/
theorem hills_gradual (params : Parameters) (hms : 0 ≤ params.ms) (hh : params.ms ≤ params.hmax)
    (hcc : 0 ≤ params.ccft) : GradualTrack params (hills params.ms) := by
  refine ⟨gradual_of_abs_deriv_le _ _ (by simp only [hills]; fun_prop) fun x => ?_,
    fun x y => ?_⟩
  · have hDeriv : deriv (fun p => params.ms * Real.sin p) x = params.ms * Real.cos x := by
      simp
    simp only [hills, hDeriv, abs_mul, abs_of_nonneg hms]
    calc params.ms * |Real.cos x| ≤ params.ms * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) hms
      _ ≤ params.hmax := by linarith
  · simpa [hills] using mul_nonneg hcc (abs_nonneg (x - y))

/-- The hills are not constant unless the slope bound is zero. -/
theorem hills_not_constant (ms : ℝ) (hms : 0 < ms) :
    (hills ms).slope 0 ≠ (hills ms).slope (Real.pi / 2) := by
  simpa [hills] using hms.ne

/-! ## Section V-B: curve resistance averaged over the train -/

/-- Curve acceleration of a train of length `len` with its head at `p`: the curvature
`curvature` of the track averaged over the train, times the resistance coefficient `coeff`
(Section V-B, footnote 2, with `curvature = 1 / r`). Curves only decelerate. -/
def averagedCurve (coeff len : ℝ) (curvature : ℝ → ℝ) (p : ℝ) : ℝ :=
  -(coeff / len) * ∫ x in (p - len)..p, curvature x

/-- The integral under the train is the integral up to the head minus the integral up to the
tail. -/
private theorem integral_under_train (len : ℝ) (curvature : ℝ → ℝ)
    (hInt : ∀ a b, IntervalIntegrable curvature MeasureTheory.volume a b) (q : ℝ) :
    ∫ x in (q - len)..q, curvature x =
      (∫ x in (0 : ℝ)..q, curvature x) - ∫ x in (0 : ℝ)..(q - len), curvature x := by
  rw [intervalIntegral.integral_interval_sub_left (hInt _ _) (hInt _ _)]

/-- Section V-B for a continuous curvature: while the head moves, the curvature under the
train changes only by what enters at the head and leaves at the tail. -/
theorem hasDerivAt_averagedCurve (coeff len : ℝ) (curvature : ℝ → ℝ)
    (hCont : Continuous curvature) (p : ℝ) :
    HasDerivAt (averagedCurve coeff len curvature)
      (-(coeff / len) * (curvature p - curvature (p - len))) p := by
  have hHead : HasDerivAt (fun q => ∫ x in (0 : ℝ)..q, curvature x) (curvature p) p :=
    intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable _ _)
      (hCont.stronglyMeasurableAtFilter _ _) hCont.continuousAt
  have hTail : HasDerivAt (fun q => ∫ x in (0 : ℝ)..(q - len), curvature x)
      (curvature (p - len)) p := by
    have hInner : HasDerivAt (fun q => ∫ x in (0 : ℝ)..q, curvature x) (curvature (p - len))
        (p - len) :=
      intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable _ _)
        (hCont.stronglyMeasurableAtFilter _ _) hCont.continuousAt
    have h := hInner.scomp p ((hasDerivAt_id p).sub_const len)
    simpa [Function.comp_def] using h
  have h := (hHead.sub hTail).const_mul (-(coeff / len))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  simp only [averagedCurve,
    integral_under_train len curvature (fun _ _ => hCont.intervalIntegrable _ _)]
  rfl

/-- The integral of a curvature between `0` and `maxCurvature` over `[a, b]` is between `0` and
`maxCurvature * (b - a)`. -/
private theorem integral_curvature_mem (curvature : ℝ → ℝ) (maxCurvature a b : ℝ) (hab : a ≤ b)
    (hInt : IntervalIntegrable curvature MeasureTheory.volume a b)
    (hRange : ∀ x, 0 ≤ curvature x ∧ curvature x ≤ maxCurvature) :
    0 ≤ ∫ x in a..b, curvature x ∧ ∫ x in a..b, curvature x ≤ maxCurvature * (b - a) := by
  refine ⟨intervalIntegral.integral_nonneg hab fun x _ => (hRange x).1, ?_⟩
  have h := intervalIntegral.integral_mono_on hab hInt intervalIntegrable_const
    fun x _ => (hRange x).2
  simpa [mul_comm] using h

/-- Moving the head from `q` to `p ≥ q` adds the curvature on `[q, p]` and drops the curvature on
`[q - len, p - len]`; both lie between `0` and `maxCurvature * (p - q)`. -/
private theorem averagedCurve_rise (coeff len maxCurvature : ℝ) (curvature : ℝ → ℝ)
    (hCoeff : 0 ≤ coeff) (hLen : 0 < len)
    (hInt : ∀ a b, IntervalIntegrable curvature MeasureTheory.volume a b)
    (hRange : ∀ x, 0 ≤ curvature x ∧ curvature x ≤ maxCurvature) (p q : ℝ) (hqp : q ≤ p) :
    |averagedCurve coeff len curvature p - averagedCurve coeff len curvature q| ≤
      coeff * maxCurvature / len * |p - q| := by
  have hEnter := integral_curvature_mem curvature maxCurvature q p hqp (hInt _ _) hRange
  have hLeave := integral_curvature_mem curvature maxCurvature (q - len) (p - len)
    (by linarith) (hInt _ _) hRange
  have hSplit : averagedCurve coeff len curvature p - averagedCurve coeff len curvature q =
      -(coeff / len) *
        ((∫ x in q..p, curvature x) - ∫ x in (q - len)..(p - len), curvature x) := by
    simp only [averagedCurve, integral_under_train len curvature hInt]
    rw [← intervalIntegral.integral_interval_sub_left (hInt 0 p) (hInt 0 q),
      ← intervalIntegral.integral_interval_sub_left (hInt 0 (p - len)) (hInt 0 (q - len))]
    ring
  have hDiff : |(∫ x in q..p, curvature x) - ∫ x in (q - len)..(p - len), curvature x| ≤
      maxCurvature * (p - q) := by
    rw [abs_le]
    constructor <;> nlinarith [hEnter.1, hEnter.2, hLeave.1, hLeave.2]
  rw [hSplit, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hCoeff hLen.le),
    abs_of_nonneg (sub_nonneg.mpr hqp)]
  calc coeff / len * |(∫ x in q..p, curvature x) - ∫ x in (q - len)..(p - len), curvature x|
      ≤ coeff / len * (maxCurvature * (p - q)) :=
        mul_le_mul_of_nonneg_left hDiff (div_nonneg hCoeff hLen.le)
    _ = coeff * maxCurvature / len * (p - q) := by ring

/-- Section V-B's bound `ccft`: with curvature between `0` and `maxCurvature`, the averaged curve
acceleration changes by at most `coeff * maxCurvature / len` per unit length. The curvature may
jump; it only has to be integrable. -/
theorem averagedCurve_gradual (coeff len maxCurvature : ℝ) (curvature : ℝ → ℝ)
    (hCoeff : 0 ≤ coeff) (hLen : 0 < len)
    (hInt : ∀ a b, IntervalIntegrable curvature MeasureTheory.volume a b)
    (hRange : ∀ x, 0 ≤ curvature x ∧ curvature x ≤ maxCurvature) (p q : ℝ) :
    |averagedCurve coeff len curvature p - averagedCurve coeff len curvature q| ≤
      coeff * maxCurvature / len * |p - q| := by
  rcases le_total q p with hqp | hpq
  · exact averagedCurve_rise coeff len maxCurvature curvature hCoeff hLen hInt hRange p q hqp
  · rw [abs_sub_comm, abs_sub_comm p q]
    exact averagedCurve_rise coeff len maxCurvature curvature hCoeff hLen hInt hRange q p hpq

/-- Sections V-A and V-B together: a slope map that changes by at most `hmax` per unit length
and the curve acceleration averaged over a train of length `len` make a gradual track, with
`ccft = coeff * maxCurvature / len`. -/
theorem gradual_of_averagedCurve (params : Parameters) (slope : ℝ → ℝ)
    (coeff len maxCurvature : ℝ) (curvature : ℝ → ℝ)
    (hSlope : ∀ x y, |slope x - slope y| ≤ params.hmax * |x - y|)
    (hCcft : params.ccft = coeff * maxCurvature / len)
    (hCoeff : 0 ≤ coeff) (hLen : 0 < len)
    (hInt : ∀ a b, IntervalIntegrable curvature MeasureTheory.volume a b)
    (hRange : ∀ x, 0 ≤ curvature x ∧ curvature x ≤ maxCurvature) :
    GradualTrack params { slope := slope, curve := averagedCurve coeff len curvature } :=
  ⟨hSlope, fun x y => hCcft ▸
    averagedCurve_gradual coeff len maxCurvature curvature hCoeff hLen hInt hRange x y⟩

/-! ## The worst case of Section V-B: a straight track running into a curve -/

/-- The averaged curve acceleration lies between `-(coeff * maxCurvature)` and `0`: the train is
at worst entirely on the tightest curve. -/
private theorem averagedCurve_mem (coeff len maxCurvature : ℝ) (curvature : ℝ → ℝ)
    (hCoeff : 0 ≤ coeff) (hLen : 0 < len)
    (hInt : ∀ a b, IntervalIntegrable curvature MeasureTheory.volume a b)
    (hRange : ∀ x, 0 ≤ curvature x ∧ curvature x ≤ maxCurvature) (p : ℝ) :
    -(coeff * maxCurvature) ≤ averagedCurve coeff len curvature p ∧
      averagedCurve coeff len curvature p ≤ 0 := by
  obtain ⟨hLow, hHigh⟩ := integral_curvature_mem curvature maxCurvature (p - len) p
    (by linarith) (hInt _ _) hRange
  have hk : 0 ≤ coeff / len := div_nonneg hCoeff hLen.le
  have hScaled := mul_le_mul_of_nonneg_left hHigh hk
  have hFull : coeff / len * (maxCurvature * (p - (p - len))) = coeff * maxCurvature := by
    field_simp
    ring
  simp only [averagedCurve]
  constructor <;> nlinarith [mul_nonneg hk hLow]

/-- Curvature of a track that is straight before position `0` and curves with curvature
`maxCurvature` after it. -/
def straightThenArc (maxCurvature : ℝ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else maxCurvature

private theorem straightThenArc_intervalIntegrable (maxCurvature : ℝ) (hMax : 0 ≤ maxCurvature)
    (a b : ℝ) : IntervalIntegrable (straightThenArc maxCurvature) MeasureTheory.volume a b := by
  have hMono : Monotone (straightThenArc maxCurvature) := by
    intro x y hxy
    unfold straightThenArc
    split_ifs <;> first | exact le_rfl | exact hMax | linarith
  exact hMono.intervalIntegrable

private theorem straightThenArc_mem (maxCurvature : ℝ) (hMax : 0 ≤ maxCurvature) (x : ℝ) :
    0 ≤ straightThenArc maxCurvature x ∧ straightThenArc maxCurvature x ≤ maxCurvature := by
  unfold straightThenArc
  split_ifs <;> simp [hMax]

/-- A level track without curves. -/
def straightLevel : Track where
  slope _ := 0
  curve _ := 0

/-- A level track that is straight before position `0` and curves with curvature
`maxCurvature` after it, with the curve acceleration averaged over a train of length `len`. -/
def curveEntry (coeff len maxCurvature : ℝ) : Track where
  slope _ := 0
  curve := averagedCurve coeff len (straightThenArc maxCurvature)

/-- The curve entry changes gradually, with `ccft = coeff * maxCurvature / len`. -/
theorem curveEntry_gradual (params : Parameters) (coeff len maxCurvature : ℝ)
    (hh : 0 ≤ params.hmax) (hCcft : params.ccft = coeff * maxCurvature / len)
    (hCoeff : 0 ≤ coeff) (hLen : 0 < len) (hMax : 0 ≤ maxCurvature) :
    GradualTrack params (curveEntry coeff len maxCurvature) := by
  refine gradual_of_averagedCurve params _ coeff len maxCurvature _ (fun x y => ?_) hCcft
    hCoeff hLen (straightThenArc_intervalIntegrable maxCurvature hMax)
    (straightThenArc_mem maxCurvature hMax)
  simpa using mul_nonneg hh (abs_nonneg (x - y))

/-- Parameters that suit a straight level track suit the curve entry, if the curve bound `mc`
covers a train entirely on the curve and `ccft = coeff * maxCurvature / len`. -/
theorem curveEntry_trackBounds (params : Parameters) (coeff len maxCurvature : ℝ)
    (hStraight : TrackBounds params straightLevel)
    (hmc : params.mc ≤ -(coeff * maxCurvature))
    (hCcft : params.ccft = coeff * maxCurvature / len)
    (hCoeff : 0 ≤ coeff) (hLen : 0 < len) (hMax : 0 ≤ maxCurvature) :
    TrackBounds params (curveEntry coeff len maxCurvature) := by
  obtain ⟨⟨hamax, hbmax, ha1, ha2, hms, hT, hbms, habmax, hmp, hSlope, -⟩,
    hams, hamsmc, hh, hmc0, hcc, -, -⟩ := hStraight
  have hRange := averagedCurve_mem coeff len maxCurvature (straightThenArc maxCurvature) hCoeff
    hLen (straightThenArc_intervalIntegrable maxCurvature hMax)
    (straightThenArc_mem maxCurvature hMax)
  exact ⟨⟨hamax, hbmax, ha1, ha2, hms, hT, hbms, habmax, hmp, hSlope, fun p => (hRange p).2⟩,
    hams, hamsmc, hh, hmc0, hcc, fun p => hmc.trans (hRange p).1,
    curveEntry_gradual params coeff len maxCurvature hh hCcft hCoeff hLen hMax⟩

/-- Theorem V.3 applies to the curve entry: the Taylor controller keeps a train entering a curve
within its movement authority. The curve acceleration has corners, so the KYX artifact's theorem,
which is about smooth track maps, does not cover this track. -/
theorem curveEntry_taylor_safe (params : Parameters) (coeff len maxCurvature e : ℝ)
    (hStraight : TrackBounds params straightLevel)
    (hmc : params.mc ≤ -(coeff * maxCurvature))
    (hCcft : params.ccft = coeff * maxCurvature / len)
    (hCoeff : 0 ≤ coeff) (hLen : 0 < len) (hMax : 0 ≤ maxCurvature) (train : Direct.Train)
    (hInit : Direct.Initial (fun v => brakeDistAir params v 0) e train) :
    ∀ res ∈ SetM.run (Direct.taylorProg params (curveEntry coeff len maxCurvature) e train),
      Direct.WithinAuthority e res :=
  Direct.taylor_safe params (curveEntry coeff len maxCurvature) e train
    (curveEntry_trackBounds params coeff len maxCurvature hStraight hmc hCcft hCoeff hLen hMax)
    hInit

end

end EMSOFT22.TrackChange
