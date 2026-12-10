import CPSLib.Examples.EMSOFT22.Direct.Model
import CPSLib.Examples.EMSOFT22.Lemmas
import CPSLib.Tactic.OdeDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Safety proofs for the EMSOFT22 train controllers, as programs

This file imports the program models and the shared lemmas
(`CPSLib.Examples.EMSOFT22.Lemmas`), not `Challenge.lean`, and proves the seven challenge
statements. The conservative proof follows the braking-margin invariant in
`IV_I_conservative.kyx`. The air-brake proof differentiates the archived stopping
distance in both buildup branches, including their common boundary, and treats
saturated braking separately. Finite-loop invariants compose those analytic steps.

The air-brake and Taylor controllers are also proved safe under Model 2's dynamics,
without the mode split. While braking, the air brakes build up at a constant rate, so
an evolution is split at the time they saturate (`evolve_split`), and the two braking
lemmas of Model 3 apply to the two parts. The comparison of saturation and stopping
time that separates Model 3's two buildup modes is not needed.

The track-aware proofs follow the KYX artifacts' differential cuts for free driving: speed
first stays below the conservative bound `baseUpperVelocity`, so slope and curve rise by
at most `hmax` and `ccft` times the distance that speed covers (`GradualTrack`). The
KYX artifacts bound slope and curve by differential invariants, which need differentiable track
maps; here the bound on the distance is enough, so track maps with corners are covered.
Slope and curve therefore stay below `upperSlope` and `upperCurve`, which bounds the
acceleration by `upperAcceleration`. The Taylor proof additionally uses that Davis
resistance decreases with speed. The freight corollary specializes the abstract Taylor
theorem.
-/

open CPSLib

namespace EMSOFT22.Direct

open Std.WP
open scoped Topology
set_option experimental.vcgen true
set_option experimental.intrinsic true

noncomputable section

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

/--
What free driving keeps, starting at `(p₀, v₀)` with released air brakes: the clock runs,
speed stays below the conservative bound, the train is between `p₀` and the distance the
conservative speed bound `baseUpperVelocity` covers, and speed and position stay below the
bounds for acceleration `q` and `c`.
-/
private def TrackFree (params : Parameters) (q c p₀ v₀ : ℝ)
    (st : MotionState) : Prop :=
  st.2.2.1 = 0 ∧ 0 ≤ st.2.2.2 ∧
    st.2.1 ≤ v₀ + (params.amax + params.ms) * st.2.2.2 ∧
    p₀ ≤ st.1 ∧
    st.1 ≤ p₀ + baseUpperVelocity params v₀ * st.2.2.2 ∧
    st.2.1 ≤ v₀ + q * st.2.2.2 ∧
    st.1 ≤ p₀ + v₀ * st.2.2.2 + c / 2 * st.2.2.2 ^ 2

private theorem trackFree_start (params : Parameters) (q c p v : ℝ) :
    TrackFree params q c p v (p, v, 0, 0) := by
  simp [TrackFree]

/--
Free driving with locomotive acceleration `al ≤ amax` keeps `TrackFree`, provided the
acceleration is at most `q` whenever speed is at least `v₀` and slope and curve are below
their bounds `upperSlope` and `upperCurve`. This follows the KYX artifacts' chain of
differential cuts: the conservative speed bound, then slope and curve, then speed and
position. The KYX artifacts bound slope and curve by differential invariants, which need
differentiable track maps. Here the train stays between `p₀` and `p₀ + u * t`, and
`GradualTrack` bounds slope and curve on that stretch.
-/
private theorem track_free (params : Parameters) (track : Track)
    (hT : TrackBounds params track) (al q c p₀ v₀ : ℝ) (domain : MotionState → Prop)
    (hdom : ∀ st, domain st → st.2.2.2 ≤ params.T ∧ 0 ≤ st.2.1)
    (hv₀ : 0 ≤ v₀) (hal : al ≤ params.amax) (hq : 0 ≤ q) (hqc : q ≤ c)
    (hacc : ∀ p v, v₀ ≤ v → track.slope p ≤ upperSlope params track p₀ v₀ →
      track.curve p ≤ upperCurve params track p₀ v₀ →
        acceleration params track al p v ≤ q) :
    Ensures (evolve (motionODE params track al 0) domain)
      (TrackFree params q c p₀ v₀)
      (fun st => TrackFree params q c p₀ v₀ st ∧ 0 ≤ st.2.1 ∧
        st.2.2.2 ≤ params.T) := by
  obtain ⟨hB, -, -, hh, -, hcc, -, hslope, hcurve⟩ := hT
  have hamax := hB.1
  have hms := hB.2.2.2.2.1
  have hTpos := hB.2.2.2.2.2.1
  have hmax := hB.2.2.2.2.2.2.2.1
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
  apply dC (cut := fun st : MotionState => p₀ - st.1 ≤ 0)
  · apply dIle (fun st : MotionState => p₀ - st.1) (fun st : MotionState => -st.2.1)
    · ode_deriv
    · intro st hst; have := hst.2.2.2.1; linarith
    · rintro ⟨p, v, ab, t⟩ ⟨⟨⟨hd, -⟩, -⟩, -⟩
      have hv := (hdom _ hd).2
      dsimp only at hv ⊢
      linarith
  apply dC (cut := fun st : MotionState =>
    st.1 - p₀ - baseUpperVelocity params v₀ * st.2.2.2 ≤ 0)
  · apply dIle (fun st : MotionState => st.1 - p₀ - baseUpperVelocity params v₀ * st.2.2.2)
      (fun st : MotionState => st.2.1 - baseUpperVelocity params v₀)
    · ode_deriv
    · intro st hst; have := hst.2.2.2.2.1; linarith
    · rintro ⟨p, v, ab, t⟩ ⟨⟨⟨⟨hd, -⟩, -⟩, hvt⟩, -⟩
      obtain ⟨ht, -⟩ := hdom _ hd
      have hvu := hspeed v t hvt ht
      dsimp only
      linarith
  apply dC (cut := fun st : MotionState => st.2.1 ≤ v₀ + q * st.2.2.2)
  · intro st hst
    apply evolve_speed_bound _ _ v₀ q hq (fun _ => rfl) ?_ st
      ⟨hst.2.1, hst.2.2.2.2.2.1⟩
    rintro ⟨p, v, ab, t⟩ ⟨⟨⟨⟨⟨hd, hab⟩, -⟩, -⟩, hBehind⟩, hAhead⟩ hle
    obtain ⟨ht, -⟩ := hdom _ hd
    dsimp only at hab hBehind hAhead
    have hs := rise_le_of_gradual track.slope params.hmax (baseUpperVelocity params v₀) t p₀ p
      hslope hh (by linarith) (by linarith)
    have hc := rise_le_of_gradual track.curve params.ccft (baseUpperVelocity params v₀) t p₀ p
      hcurve hcc (by linarith) (by linarith)
    have hs' := slope_le_upper params track hB p₀ v₀ p t (mul_nonneg hh hu) ht hs
    have hc' := curve_le_upper params track hB p₀ v₀ p t (mul_nonneg hcc hu) ht hc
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
      TrackFree params q c train.p train.v (s.p, s.v, s.ab, s.t) ∧ 0 ≤ s.v ∧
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
  exact ⟨hv, ha.le, conservative_of_bounds params hB.2.2.2.2.2.2.1 e c p₀ v₀ _ _ _ hv₀ hc
    hguard ht hT hv hvel hpos⟩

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

private theorem air_step (params : Parameters) (track : Track) (e : ℝ)
    (stopDist : Train → ℝ) (bookkeeping : Train → ℝ) (hT : TrackBounds params track)
    (hfree : ∀ s : Train, 0 ≤ s.v → stopDist s < e - s.p →
      FreeChoice params track e s.p s.v)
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

/-!
### Braking under Model 2

The braking proof of Model 3 needs only two regions: air brakes still building up
(`abmax ≤ ab`, `air_ramp_braking`) or saturated (`ab ≤ abmax`, `air_saturated_braking`). The
comparison of saturation and stopping time that separates the two buildup modes is not used.
While braking, `ab` falls at the constant rate `mp`, so a Model 2 evolution is in the first
region up to the saturation time and in the second after it. Splitting the evolution at that
time (`evolve_split`) gives braking under Model 2 from the two lemmas.
-/

/-- Along the train ODE, the unsaturated air-brake acceleration changes at the rate `mb`. -/
private theorem airBrake_along (params : Parameters) (track : Track) (al mb : ℝ)
    (domain : MotionState → Prop) (s₀ : MotionState) (d : ℝ) (path : ℝ → MotionState)
    (hEvolution : IsEvolution path (Evolvable.denotation (motionODE params track al mb))
      domain s₀ d) :
    ∀ t ∈ Set.Icc 0 d, (path t).2.2.1 = s₀.2.2.1 + mb * t := by
  intro t ht
  have hRate : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt (fun u => (path u).2.2.1 - mb * u) 0 (Set.Icc 0 t) u := by
    intro u hu
    have hInterval : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 d := Set.Icc_subset_Icc_right ht.2
    have h := (OdeDeriv.hasDerivWithinAt_fst (OdeDeriv.hasDerivWithinAt_snd
      (OdeDeriv.hasDerivWithinAt_snd (hEvolution.2.2 u (hInterval hu))))).mono hInterval
    have hSub := h.sub ((hasDerivWithinAt_id u (Set.Icc 0 t)).const_mul mb)
    convert hSub using 1
    · funext u
      simp
    · obtain ⟨p, v, ab, τ⟩ := path u
      simp [motionODE]
  have hConst := SemanticODE.preservedByDerivative_eq t ht.1 _ (fun _ => 0) hRate
    (fun _ _ => rfl)
  rw [hEvolution.1] at hConst
  linarith

/-- Braking under Model 2 keeps the air-brake invariant: the evolution is split at the time
the air brakes saturate. -/
private theorem model2_braking (params : Parameters) (track : Track) (e : ℝ)
    (hB : Bounds params track) :
    Ensures (evolve (motionODE params track (-params.bmax) params.mp) (motionDomain params))
      (fun st : MotionState => st.2.2.1 ≤ 0 ∧
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0)
      (fun st : MotionState => 0 ≤ st.2.1 ∧ st.2.2.1 ≤ 0 ∧
        brakeDistAir params st.2.1 (max st.2.2.1 params.abmax) + st.1 - e < 0) := by
  have hm := hB.2.2.2.2.2.2.2.2.1
  intro s₀ hPre st hst
  obtain ⟨d, hd, path, hEvolution, rfl⟩ := (mem_evolve_iff _ _ _ _).mp hst
  have hAb := airBrake_along params track _ _ _ s₀ d path hEvolution
  have hRamp := air_ramp_braking params track e
    (fun st => motionDomain params st ∧ params.abmax ≤ st.2.2.1) hB
    (fun st h => ⟨(motionDomain_facts params st h.1).2, h.2⟩)
  have hSaturated := air_saturated_braking params track e
    (fun st => motionDomain params st ∧ st.2.2.1 ≤ params.abmax) hB
    (fun st h => ⟨(motionDomain_facts params st h.1).2, h.2⟩)
  by_cases hSat₀ : s₀.2.2.1 ≤ params.abmax
  · -- Already saturated: the whole evolution is saturated braking.
    refine hSaturated s₀ hPre _ ((mem_evolve_iff _ _ _ _).mpr ⟨d, hd, path,
      ⟨hEvolution.1, fun t ht => ⟨hEvolution.2.1 t ht, ?_⟩, hEvolution.2.2⟩, rfl⟩)
    rw [hAb t ht]
    nlinarith [ht.1]
  · -- Still building up: saturation at `tₐ`, possibly after the evolution ends.
    push Not at hSat₀
    set tₐ := (params.abmax - s₀.2.2.1) / params.mp with htₐ
    have hRateₐ : params.mp * tₐ = params.abmax - s₀.2.2.1 := by
      rw [htₐ, ← mul_div_assoc]
      exact mul_div_cancel_left₀ _ hm.ne
    have hRampUntil : ∀ t, t ≤ tₐ → params.abmax ≤ s₀.2.2.1 + params.mp * t := by
      intro t ht; nlinarith [mul_le_mul_of_nonpos_left ht hm.le]
    by_cases hShort : d ≤ tₐ
    · refine hRamp s₀ hPre _ ((mem_evolve_iff _ _ _ _).mpr ⟨d, hd, path,
        ⟨hEvolution.1, fun t ht => ⟨hEvolution.2.1 t ht, ?_⟩, hEvolution.2.2⟩, rfl⟩)
      rw [hAb t ht]
      exact hRampUntil t (ht.2.trans hShort)
    · push Not at hShort
      have htₐ₀ : 0 ≤ tₐ := by
        rw [htₐ]; exact div_nonneg_of_nonpos (by linarith) hm.le
      have hSplit := evolve_split (motionODE params track (-params.bmax) params.mp)
        (fun st => motionDomain params st ∧ params.abmax ≤ st.2.2.1)
        (fun st => motionDomain params st ∧ st.2.2.1 ≤ params.abmax) s₀ d tₐ path
        hEvolution.1 hEvolution.2.2 ⟨htₐ₀, hShort.le⟩
        (fun t ht => ⟨hEvolution.2.1 t ⟨ht.1, ht.2.trans hShort.le⟩, by
          rw [hAb t ⟨ht.1, ht.2.trans hShort.le⟩]; exact hRampUntil t ht.2⟩)
        (fun t ht => ⟨hEvolution.2.1 t ⟨htₐ₀.trans ht.1, ht.2⟩, by
          rw [hAb t ⟨htₐ₀.trans ht.1, ht.2⟩]
          nlinarith [mul_le_mul_of_nonpos_left ht.1 hm.le]⟩)
      obtain ⟨-, hAbₐ, hMarginₐ⟩ := hRamp s₀ hPre _ hSplit.1
      exact hSaturated _ ⟨hAbₐ, hMarginₐ⟩ _ hSplit.2

/-- One control cycle with Model 2's dynamics keeps the air-brake invariant: free driving as in
the slope-and-curve proof, and braking split at saturation. -/
private theorem air_step_model2 (params : Parameters) (track : Track) (e : ℝ)
    (stopDist : Train → ℝ) (hT : TrackBounds params track)
    (hfree : ∀ s : Train, 0 ≤ s.v → stopDist s < e - s.p →
      FreeChoice params track e s.p s.v)
    (train : Train) (hinv : AirInvariant params e train) :
    ∀ controlled ∈ SetM.run (control params stopDist e train),
      ∀ res ∈ SetM.run (dynamics params track controlled), AirInvariant params e res := by
  have hB := hT.1
  have hb := hB.2.2.2.2.2.2.1
  have hm := hB.2.2.2.2.2.2.2.2.1
  have hmax := hB.2.2.2.2.2.2.2.1
  have hT0 := hB.2.2.2.2.2.1.le
  intro controlled hcontrolled res hres
  obtain ⟨st, hst, hp, hv, hab⟩ := mem_dynamics params track controlled res hres
  rcases control_cases params stopDist e train controlled hcontrolled with
    ⟨htest, hcp, hcv, hcab, hcmb, hct, -, hal, -⟩ | rfl
  · obtain ⟨c, q, hq, hqc, hacc, hmargin⟩ := hfree { train with t := 0 } hinv.1 htest
    rw [hcp, hcv, hcab, hcmb, hct] at hst
    obtain ⟨⟨hab₀, ht₀, -, -, -, hvel, hpos⟩, hv₀, htT⟩ :=
      track_free params track hT controlled.al q c train.p train.v (motionDomain params)
        (motionDomain_facts params) hinv.1 hal.le hq hqc
        (fun p v hle hs hc => hacc controlled.al hal.le p v hle hs hc)
        _ (trackFree_start params q c train.p train.v) st hst
    have hc : 0 ≤ c := hq.trans hqc
    have hvelT : st.2.1 ≤ train.v + q * params.T :=
      hvel.trans (by gcongr)
    have hposT : st.1 ≤ train.p + train.v * params.T + c / 2 * params.T ^ 2 :=
      hpos.trans (by gcongr; exact hinv.1)
    have hupper : 0 ≤ train.v + q * params.T := add_nonneg hinv.1 (mul_nonneg hq hT0)
    have hD := Braking.air_mono params hb hm hmax hv₀ hupper hvelT
    refine ⟨hv ▸ hv₀, by rw [hab, hab₀], ?_⟩
    rw [hv, hab, hp, hab₀, max_eq_left hmax.le]
    dsimp only at hmargin hD
    linarith
  · dsimp only at hst
    obtain ⟨h1, h2, h3⟩ := model2_braking params track e hB (train.p, train.v, train.ab, 0)
      ⟨hinv.2.1, hinv.2.2⟩ st hst
    exact ⟨hv ▸ h1, hab ▸ h2, by rw [hv, hab, hp]; exact h3⟩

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
      _ (trackFree_start params c c p₀ v₀) final hfinal
  refine ⟨hv, ha.le, conservative_of_bounds params hb e c p₀ v₀ _ _ _ hv₀ hc.le ?_ ht hTle hv
    hvel hpos⟩
  simpa only [stopDistSlope, upperDistance, upperVelocity, ← hc_def] using hguard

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
      (fun s hv htest => air_free_choice params track e hT s.p s.v hv htest))
    train (air_invariant_initial params track e train hT.1 hinit) res hrun

/-!
## Taylor controller and physical instantiation
-/

/-- Theorem V.3 / `V_III_taylor.kyx`, with the KYX artifact's guarded Taylor test and fallback. -/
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
      (fun s hv htest => taylor_free_choice params track e hT s.p s.v hv htest))
    train (air_invariant_initial params track e train hT.1 hinit) res hrun

/-!
## Air-brake and Taylor controllers with Model 2's dynamics
-/

/--
Theorem V.2 with Model 2's dynamics: the same invariant as for Model 3, with braking split at
the saturation time instead of by modes.
-/
theorem air_brake_model2_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (fun v => brakeDistAir params v 0) e train →
        ∀ res ∈ SetM.run (airBrakeModel2Prog params track e train),
          WithinAuthority e res := by
  intro params track e train hT hinit res hrun
  apply air_invariant_safe params track e hT.1 res
  exact trainProg_invariant params
    (fun train => stopDistAir params track train.p train.v) e
    (dynamics params track) (AirInvariant params e)
    (air_step_model2 params track e _ hT
      (fun s hv htest => air_free_choice params track e hT s.p s.v hv htest))
    train (air_invariant_initial params track e train hT.1 hinit) res hrun

/-- Theorem V.3 with Model 2's dynamics. -/
theorem taylor_model2_safe :
    ∀ (params : Parameters) (track : Track) (e : ℝ) (train : Train),
      TrackBounds params track → Initial (fun v => brakeDistAir params v 0) e train →
        ∀ res ∈ SetM.run (taylorModel2Prog params track e train),
          WithinAuthority e res := by
  intro params track e train hT hinit res hrun
  apply air_invariant_safe params track e hT.1 res
  exact trainProg_invariant params
    (fun train => stopDistGuardedTaylor params track train.p train.v) e
    (dynamics params track) (AirInvariant params e)
    (air_step_model2 params track e _ hT
      (fun s hv htest => taylor_free_choice params track e hT s.p s.v hv htest))
    train (air_invariant_initial params track e train hT.1 hinit) res hrun

/--
Corollary VI.1 / `VI_I_taylor_freight.kyx`: safety after substituting FRA force
coefficients and track maps. Bounds and initial margin are required on the
instantiated model, just as in the KYX artifact; physical coefficient signs alone
do not establish these track and braking assumptions.
-/
theorem freight_safe :
    ∀ (freight : Freight) (params : Parameters) (e : ℝ) (train : Train),
      TrackBounds (freight.parameters params) freight.track →
        Initial (fun v => brakeDistAir (freight.parameters params) v 0) e train →
          ∀ res ∈ SetM.run (freightProg freight params e train),
            WithinAuthority e res := by
  intro freight params e train hT hinit res hrun
  exact taylor_safe (freight.parameters params) freight.track e train hT hinit res hrun

end

end EMSOFT22.Direct
