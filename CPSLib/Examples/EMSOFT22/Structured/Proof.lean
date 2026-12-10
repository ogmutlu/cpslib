import CPSLib.Examples.EMSOFT22.Structured.Model
import CPSLib.Examples.EMSOFT22.Lemmas
import CPSLib.Stdlib.ModelFacts
import CPSLib.Tactic.OdeDeriv
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Proofs of the verified claims for the EMSOFT22 train controllers, as hybrid models

This file imports the hybrid models and the shared lemmas (`CPSLib.Examples.EMSOFT22.Lemmas`),
not `Challenge.lean`, and proves the five verified claims: the controllers are safe
(`conservative_safe` and the others, with the invariants of `Direct/Proof.lean`, proved through
`SimpleTimeTriggeredModel.Safety`), and runs continue on a track with gradual changes
(`trainModel_timeLockFree`).
-/

open CPSLib Std.WP

open scoped Topology
set_option experimental.vcgen true

namespace EMSOFT22.Structured

noncomputable section

/-! ## Specifications -/

/-- The train is strictly before the end of its movement authority `e`. -/
def WithinAuthority (e : ℝ) : TrainState → Prop
  | { p, .. } => 0 < e - p

/-- The train moves forward with released air brakes, and braking now it stops before `e`
according to the braking distance `brakeDist`. -/
def Initial (brakeDist : ℝ → ℝ) (e : ℝ) : TrainState → Prop
  | { p, v, ab } => 0 ≤ v ∧ ab = 0 ∧ brakeDist v < e - p

/-! ## Safety

The safety arguments of `Direct/Proof.lean`, on the hybrid models: an invariant on the state
that every decision keeps for a period (`SimpleTimeTriggeredModel.Safety`), so every run keeps
it (`Safety.ensures`). The conservative and slope-and-curve controllers keep the conservative
braking margin (`ConservativeInvariant`), the air-brake and Taylor controllers the air-brake
margin (`AirInvariant`). A held train does not move, so it keeps every invariant
(`hold_staysIn`).

Braking is Model 2's motion: the air brakes build up at a constant rate, so a braking flow is
split at the time they saturate (`air_braking`). Free driving follows the KYX artifacts'
differential cuts (`track_free`).

The facts about braking distances and track bounds that do not involve the model are in
`CPSLib.Examples.EMSOFT22.Lemmas`.
-/

/-! ### Invariants -/

/-- The conservative braking margin of Theorems IV.1 and V.1. -/
def ConservativeInvariant (params : Parameters) (e : ℝ) : TrainState → Prop
  | { p, v, ab } => 0 ≤ v ∧ ab ≤ 0 ∧ v ^ 2 + 2 * (params.bmax - params.ms) * (p - e) < 0

/-- The air-brake margin of Theorems V.2 and V.3. -/
def AirInvariant (params : Parameters) (e : ℝ) : TrainState → Prop
  | { p, v, ab } => 0 ≤ v ∧ ab ≤ 0 ∧ brakeDistAir params v (max ab params.abmax) + p - e < 0

/-! ### The decisions -/

/-- A decision drives after a passed stopping test, brakes, or holds a stopped train. -/
theorem decision_cases (params : Parameters) (stopDist : ℝ → ℝ → ℝ) (e p v : ℝ)
    (c : Decision) (hc : c ∈ SetM.run (trainController params stopDist e p v)) :
    (∃ al, c = .drive al ∧ stopDist p v < e - p ∧ -params.bmax ≤ al ∧ al < params.amax) ∨
      c = .brake ∨ (c = .hold ∧ v = 0) := by
  apply SetM.of_wp_run_mem hc
  unfold trainController
  vcgen (errorOnMissingSpec := false)
  all_goals simp_all

/-- A stopped train that holds stays where it is, so it stays in every region it starts in. -/
private theorem hold_staysIn (params : Parameters) (track : Track) (region : TrainState → Prop)
    (period : PosReal) (s : TrainState) (h : region s) :
    (trainPlant params track).StaysIn region period () .hold s := by
  obtain ⟨p₀, v₀, ab₀⟩ := s
  unfold Plant.StaysIn
  refine dC (dIeq (fun ({ p, v, ab }, _) => (p - p₀) ^ 2 + (v - v₀) ^ 2 + (ab - ab₀) ^ 2)
    (fun _ => 0) ?_ ?_ ?_) ?_
  · ode_deriv [trainPlant]
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨hs, -⟩
    simp only [TrainState.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    simp
  · intro _ _
    rfl
  · apply dW
    rintro ⟨⟨p, v, ab⟩, t⟩ ⟨-, hZero⟩
    dsimp only at hZero
    have hp : p = p₀ := by nlinarith [sq_nonneg (p - p₀), sq_nonneg (v - v₀), sq_nonneg (ab - ab₀)]
    have hv : v = v₀ := by nlinarith [sq_nonneg (p - p₀), sq_nonneg (v - v₀), sq_nonneg (ab - ab₀)]
    have hab : ab = ab₀ := by
      nlinarith [sq_nonneg (p - p₀), sq_nonneg (v - v₀), sq_nonneg (ab - ab₀)]
    subst hp hv hab
    exact h

/-- The safety argument of a train model from its three kinds of flows. -/
private theorem trainModel_safety (params : Parameters) (track : Track) (hT : 0 < params.T)
    (stopDist : ℝ → ℝ → ℝ) (e : ℝ) (inv : TrainState → Prop)
    (hBrake : ∀ s, inv s → (trainPlant params track).StaysIn inv ⟨params.T, hT⟩ () .brake s)
    (hDrive : ∀ p v ab, inv ⟨p, v, ab⟩ → stopDist p v < e - p → ∀ al, -params.bmax ≤ al →
      al < params.amax →
        (trainPlant params track).StaysIn inv ⟨params.T, hT⟩ () (.drive al) ⟨p, v, 0⟩) :
    (trainModel params track hT stopDist e).Safety (fun _ _ s => inv s) where
  controller := by
    rintro ⟨⟩ c ⟨p, v, ab⟩ t hInv c' hc'
    rcases decision_cases params stopDist e p v c' hc' with
      ⟨al, rfl, htest, hlo, hhi⟩ | rfl | ⟨rfl, -⟩
    · exact hDrive p v ab hInv htest al hlo hhi
    · exact hBrake _ hInv
    · exact hold_staysIn params track inv _ _ hInv

/-! ### The conservative margin -/

/-- Braking keeps the conservative margin. -/
private theorem conservative_braking (params : Parameters) (track : Track) (e : ℝ)
    (hB : Bounds params track) (period : PosReal) (s : TrainState)
    (hInv : ConservativeInvariant params e s) :
    (trainPlant params track).StaysIn (ConservativeInvariant params e) period () .brake s := by
  obtain ⟨p₀, v₀, ab₀⟩ := s
  obtain ⟨-, hab₀, hMargin₀⟩ := hInv
  have hm := hB.2.2.2.2.2.2.2.2.1
  unfold Plant.StaysIn
  refine dC (dIle (fun ({ ab, .. }, _) => ab) (fun _ => params.mp) ?_ ?_ ?_) ?_
  · ode_deriv [trainPlant, trainODE]
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨hs, -⟩
    simp only [TrainState.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    exact hab₀
  · intro _ _
    exact hm.le
  refine dC (dIlt (fun ({ p, v, .. }, _) => v ^ 2 + 2 * (params.bmax - params.ms) * (p - e))
      (fun ({ p, v, ab }, _) => 2 * v *
        acceleration params track (-params.bmax + max ab params.abmax) p v +
          2 * (params.bmax - params.ms) * v) ?_ ?_ ?_) ?_
  · ode_deriv [trainPlant, trainODE]
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨hs, -⟩
    simp only [TrainState.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    exact hMargin₀
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨⟨-, hv⟩, hab⟩
    change 0 ≤ v at hv
    change ab ≤ 0 at hab
    have ha := acceleration_le params track hB (-params.bmax) p v ab hv hab
    dsimp only
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hv (show
      acceleration params track (-params.bmax + max ab params.abmax) p v +
        params.bmax - params.ms ≤ 0 by linarith)]
  apply dW
  rintro ⟨⟨p, v, ab⟩, t⟩ ⟨⟨⟨-, hv⟩, hab⟩, hMargin⟩
  exact ⟨hv, hab, hMargin⟩

/-- Driving with an acceleration of at most `c` from a released state `(p₀, v₀)`: the air brakes
stay released, and speed and position stay below the bounds for acceleration `c`. -/
private theorem free_bounds (params : Parameters) (track : Track) (al c p₀ v₀ : ℝ)
    (period : PosReal) (habmax : params.abmax ≤ 0)
    (hbound : ∀ p v, 0 ≤ v → acceleration params track al p v ≤ c) :
    Ensures (evolve ((trainPlant params track).dynamics () (.drive al), timeODE)
        (fun (s, t) => t ≤ (period : ℝ) ∧ (trainPlant params track).domain () s))
      (fun (s, t) => s = ⟨p₀, v₀, 0⟩ ∧ t = 0)
      (fun ({ p, v, ab }, t) => ab = 0 ∧ 0 ≤ t ∧ t ≤ period ∧ 0 ≤ v ∧ v ≤ v₀ + c * t ∧
        p ≤ p₀ + v₀ * t + c / 2 * t ^ 2) := by
  have hStart : ∀ st : TrainState × ℝ,
      (fun ((s, t) : TrainState × ℝ) => s = ⟨p₀, v₀, 0⟩ ∧ t = 0) st → st = (⟨p₀, v₀, 0⟩, 0) := by
    rintro ⟨s, t⟩ ⟨rfl, rfl⟩
    rfl
  refine dC (dIeq (fun ({ ab, .. }, _) => ab) (fun _ => 0) ?_ ?_ ?_) ?_
  · ode_deriv [trainPlant, trainODE]
  · intro st hst
    rw [hStart st hst]
  · intro _ _
    rfl
  refine dC (dIge (fun (_, t) => t) (fun _ => 1) ?_ ?_ ?_) ?_
  · ode_deriv [timeODE]
  · intro st hst
    rw [hStart st hst]
  · intro _ _
    norm_num
  refine dC (dIle (fun ({ v, .. }, t) => v - v₀ - c * t)
    (fun ({ p, v, ab }, _) => acceleration params track (al + max ab params.abmax) p v - c)
      ?_ ?_ ?_) ?_
  · ode_deriv [trainPlant, trainODE]
  · intro st hst
    rw [hStart st hst]
    simp
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨⟨⟨-, hv⟩, hab⟩, -⟩
    change 0 ≤ v at hv
    change ab = 0 at hab
    subst hab
    dsimp only
    rw [max_eq_left habmax, add_zero]
    linarith [hbound p v hv]
  refine dC (dIle (fun ({ p, .. }, t) => p - p₀ - v₀ * t - c / 2 * t ^ 2)
    (fun ({ v, .. }, t) => v - v₀ - c * t) ?_ ?_ ?_) ?_
  · ode_deriv [trainPlant, trainODE, timeODE]
  · intro st hst
    rw [hStart st hst]
    simp
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨-, hvel⟩
    exact hvel
  apply dW
  rintro ⟨⟨p, v, ab⟩, t⟩ ⟨⟨⟨⟨⟨ht, hv⟩, hab⟩, ht₀⟩, hvel⟩, hpos⟩
  change 0 ≤ v at hv
  dsimp only at hab ht₀ hvel hpos ⊢
  exact ⟨hab, ht₀, ht, hv, by linarith, by linarith⟩

/-- Free driving after the conservative test keeps the conservative margin. -/
private theorem conservative_free (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e al c p₀ v₀ : ℝ) (hB : Bounds params track) (hv₀ : 0 ≤ v₀) (hc : 0 ≤ c)
    (hbound : ∀ p v, 0 ≤ v → acceleration params track al p v ≤ c)
    (hguard : v₀ * params.T + c / 2 * params.T ^ 2 +
      brakeDistConservative params (v₀ + c * params.T) < e - p₀) :
    (trainPlant params track).StaysIn (ConservativeInvariant params e) ⟨params.T, hT⟩ ()
      (.drive al) ⟨p₀, v₀, 0⟩ := by
  unfold Plant.StaysIn
  refine dC (free_bounds params track al c p₀ v₀ ⟨params.T, hT⟩ hB.2.2.2.2.2.2.2.1.le hbound) ?_
  apply dW
  rintro ⟨⟨p, v, ab⟩, t⟩ ⟨-, hab, ht₀, ht, hv, hvel, hpos⟩
  exact ⟨hv, hab.le, conservative_of_bounds params hB.2.2.2.2.2.2.1 e c p₀ v₀ p v t hv₀ hc
    hguard ht₀ ht hv hvel hpos⟩

/-- While driving, speed stays below `v₀ + q * t` if the acceleration is at most `q` whenever
the speed is at least `v₀`. -/
private theorem speed_bound (params : Parameters) (track : Track) (al : ℝ)
    (domain pre : TrainState × ℝ → Prop) (v₀ q : ℝ) (hq : 0 ≤ q)
    (hpre : ∀ st : TrainState × ℝ, pre st → 0 ≤ st.2 ∧ st.1.v ≤ v₀ + q * st.2)
    (hbound : ∀ st : TrainState × ℝ, domain st → v₀ ≤ st.1.v →
      acceleration params track (al + max st.1.ab params.abmax) st.1.p st.1.v ≤ q) :
    Ensures (evolve (trainODE params track al 0, timeODE) domain) pre
      (fun ({ v, .. }, t) => v ≤ v₀ + q * t) := by
  intro initial hinit final hfinal
  obtain ⟨d, hd, path, hevol, rfl⟩ := (mem_evolve_iff _ _ _ _).mp hfinal
  have hv : ∀ t ∈ Set.Icc (0 : ℝ) d, HasDerivWithinAt (fun t => (path t).1.v)
      (acceleration params track (al + max (path t).1.ab params.abmax) (path t).1.p
        (path t).1.v) (Set.Icc 0 d) t :=
    fun t ht => OdeDeriv.hasDerivWithinAt_fst (OdeDeriv.hasDerivWithinAt_snd (hevol.2.2.1 t ht))
  have hClock : ∀ t ∈ Set.Icc (0 : ℝ) d,
      HasDerivWithinAt (fun t => (path t).2 - t) 0 (Set.Icc 0 d) t := by
    intro t ht
    have h := (hevol.2.2.2 t ht).sub (hasDerivWithinAt_id t (Set.Icc 0 d))
    convert h using 1
    · rfl
    · simp [timeODE]
  have hTime := SemanticODE.preservedByDerivative_eq d hd _ (fun _ => 0) hClock (fun _ _ => rfl)
  obtain ⟨ht₀, hv₀⟩ := hpre initial hinit
  have hStart := hevol.1
  have hVel := tangent_bound hd hq ht₀ hv (by rw [hStart]; exact hv₀)
    (fun t ht hle => hbound (path t) (hevol.2.1 t ht) hle)
  rw [hStart] at hTime
  simp only [sub_zero] at hTime
  change (path d).1.v ≤ v₀ + q * (path d).2
  rw [show (path d).2 = initial.2 + d by linarith]
  exact hVel

/-- Driving from a released state `(p₀, v₀)` with `al ≤ amax` on a track within `TrackBounds`:
the bounds of `free_bounds` hold if the acceleration is at most `q ≤ c` whenever the speed is at
least `v₀` and slope and curve are below `upperSlope` and `upperCurve`. Speed first stays below
the conservative bound `baseUpperVelocity`, so the train stays between `p₀` and
`p₀ + baseUpperVelocity * t`, where slope and curve rise by at most `hmax` and `ccft` times that
distance (`GradualTrack`). -/
private theorem track_free (params : Parameters) (track : Track)
    (hT : TrackBounds params track) (al q c p₀ v₀ : ℝ) (hv₀ : 0 ≤ v₀) (hal : al ≤ params.amax)
    (hq : 0 ≤ q) (hqc : q ≤ c)
    (hacc : ∀ p v, v₀ ≤ v → track.slope p ≤ upperSlope params track p₀ v₀ →
      track.curve p ≤ upperCurve params track p₀ v₀ →
        acceleration params track al p v ≤ q) :
    Ensures (evolve ((trainPlant params track).dynamics () (.drive al), timeODE)
        (fun (s, t) => t ≤ params.T ∧ (trainPlant params track).domain () s))
      (fun (s, t) => s = ⟨p₀, v₀, 0⟩ ∧ t = 0)
      (fun ({ p, v, ab }, t) => ab = 0 ∧ 0 ≤ t ∧ t ≤ params.T ∧ 0 ≤ v ∧ v ≤ v₀ + q * t ∧
        p ≤ p₀ + v₀ * t + c / 2 * t ^ 2) := by
  obtain ⟨hB, -, -, hh, -, hcc, -, hslope, hcurve⟩ := hT
  have hms := hB.2.2.2.2.1
  have hmax := hB.2.2.2.2.2.2.2.1
  have hK : 0 ≤ params.amax + params.ms := by linarith [hB.1]
  have hu : 0 ≤ baseUpperVelocity params v₀ := by
    have := hB.2.2.2.2.2.1
    dsimp [baseUpperVelocity]
    positivity
  have hStart : ∀ st : TrainState × ℝ,
      (fun ((s, t) : TrainState × ℝ) => s = ⟨p₀, v₀, 0⟩ ∧ t = 0) st → st = (⟨p₀, v₀, 0⟩, 0) := by
    rintro ⟨s, t⟩ ⟨rfl, rfl⟩
    rfl
  refine dC (dIeq (fun ({ ab, .. }, _) => ab) (fun _ => 0) ?_ ?_ ?_) ?_
  · ode_deriv [trainPlant, trainODE]
  · intro st hst
    rw [hStart st hst]
  · intro _ _
    rfl
  refine dC (dIge (fun (_, t) => t) (fun _ => 1) ?_ ?_ ?_) ?_
  · ode_deriv [timeODE]
  · intro st hst
    rw [hStart st hst]
  · intro _ _
    norm_num
  -- The conservative speed bound.
  refine dC (dIle (fun ({ v, .. }, t) => v - v₀ - (params.amax + params.ms) * t)
    (fun ({ p, v, ab }, _) =>
      acceleration params track (al + max ab params.abmax) p v - (params.amax + params.ms))
      ?_ ?_ ?_) ?_
  · ode_deriv [trainPlant, trainODE]
  · intro st hst
    rw [hStart st hst]
    simp
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨⟨⟨-, hv⟩, hab⟩, -⟩
    change 0 ≤ v at hv
    change ab = 0 at hab
    subst hab
    dsimp only
    rw [max_eq_left hmax.le, add_zero]
    linarith [acceleration_base_le params track hB al p v hv]
  -- The train stays between `p₀` and `p₀ + baseUpperVelocity * t`.
  refine dC (dIle (fun ({ p, .. }, _) => p₀ - p) (fun ({ v, .. }, _) => -v) ?_ ?_ ?_) ?_
  · ode_deriv [trainPlant, trainODE]
  · intro st hst
    rw [hStart st hst]
    simp
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨⟨⟨⟨-, hv⟩, -⟩, -⟩, -⟩
    change 0 ≤ v at hv
    dsimp only
    linarith
  refine dC (dIle (fun ({ p, .. }, t) => p - p₀ - baseUpperVelocity params v₀ * t)
    (fun ({ v, .. }, _) => v - baseUpperVelocity params v₀) ?_ ?_ ?_) ?_
  · ode_deriv [trainPlant, trainODE]
  · intro st hst
    rw [hStart st hst]
    simp
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨⟨⟨⟨⟨ht, -⟩, -⟩, -⟩, hvK⟩, -⟩
    dsimp only at ht hvK ⊢
    have := mul_le_mul_of_nonneg_left ht hK
    dsimp [baseUpperVelocity]
    linarith
  -- The speed bound for `q`.
  refine dC (fun st hst => speed_bound params track al _ _ v₀ q hq
    (fun st hst => by rw [hStart st hst]; simp) ?_ st hst) ?_
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨⟨⟨⟨⟨⟨ht, -⟩, hab⟩, -⟩, -⟩, hBehind⟩, hAhead⟩ hle
    dsimp only at ht hab hBehind hAhead hle ⊢
    subst hab
    have hs := rise_le_of_gradual track.slope params.hmax (baseUpperVelocity params v₀) t p₀ p
      hslope hh (by linarith) (by linarith)
    have hc := rise_le_of_gradual track.curve params.ccft (baseUpperVelocity params v₀) t p₀ p
      hcurve hcc (by linarith) (by linarith)
    have hs' := slope_le_upper params track hB p₀ v₀ p t (mul_nonneg hh hu) ht hs
    have hc' := curve_le_upper params track hB p₀ v₀ p t (mul_nonneg hcc hu) ht hc
    rw [max_eq_left hmax.le, add_zero]
    exact hacc p v hle hs' hc'
  -- The position bound for `c`.
  refine dC (dIle (fun ({ p, .. }, t) => p - p₀ - v₀ * t - c / 2 * t ^ 2)
    (fun ({ v, .. }, t) => v - v₀ - c * t) ?_ ?_ ?_) ?_
  · ode_deriv [trainPlant, trainODE, timeODE]
  · intro st hst
    rw [hStart st hst]
    simp
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨⟨⟨⟨⟨⟨-, -⟩, ht⟩, -⟩, -⟩, -⟩, hvq⟩
    dsimp only at ht hvq ⊢
    nlinarith [mul_le_mul_of_nonneg_right hqc ht]
  apply dW
  rintro ⟨⟨p, v, ab⟩, t⟩ ⟨⟨⟨⟨⟨⟨⟨⟨ht, hv⟩, hab⟩, ht₀⟩, -⟩, -⟩, -⟩, hvq⟩, hpos⟩
  change 0 ≤ v at hv
  dsimp only at hab ht₀ hvq hpos ⊢
  exact ⟨hab, ht₀, ht, hv, hvq, by linarith⟩

/-- Free driving after the slope-and-curve test keeps the conservative margin. -/
private theorem slope_free (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) (al p₀ v₀ : ℝ) (hal : al ≤ params.amax) (hv₀ : 0 ≤ v₀)
    (hguard : stopDistSlope params track p₀ v₀ < e - p₀) :
    (trainPlant params track).StaysIn (ConservativeInvariant params e) ⟨params.T, hT⟩ ()
      (.drive al) ⟨p₀, v₀, 0⟩ := by
  have hB := hBounds.1
  set c := upperAcceleration params track p₀ v₀ with hc_def
  have hc := upperAcceleration_pos params track hBounds p₀ v₀ hv₀
  unfold Plant.StaysIn
  refine dC (track_free params track hBounds al c c p₀ v₀ hv₀ hal hc.le le_rfl ?_) ?_
  · intro p v hle hs hcv
    have h := acceleration_le_upper params track al p₀ v₀ p v hal hs hcv
    have hR := resistance_nonpos params track hB v (hv₀.trans hle)
    linarith
  apply dW
  rintro ⟨⟨p, v, ab⟩, t⟩ ⟨-, hab, ht₀, ht, hv, hvel, hpos⟩
  refine ⟨hv, hab.le, conservative_of_bounds params hB.2.2.2.2.2.2.1 e c p₀ v₀ p v t hv₀
    hc.le ?_ ht₀ ht hv hvel hpos⟩
  simpa only [stopDistSlope, upperDistance, upperVelocity, ← hc_def] using hguard

/-- Theorem IV.1: the conservative controller keeps the train within its movement authority. -/
theorem conservative_safe (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : Bounds params track) :
    ∀ x : Config Unit Decision TrainState, Initial (brakeDistConservative params) e x.state →
      ∀ y ∈ SetM.run ((conservative params track hT e).program x), WithinAuthority e y.state := by
  have hb := hBounds.2.2.2.2.2.2.1
  have hc : 0 ≤ params.amax + params.ms := by linarith [hBounds.1, hBounds.2.2.2.2.1]
  have hSafety := trainModel_safety params track hT (fun _ v => stopDistConservative params v) e
    (ConservativeInvariant params e)
    (fun s hs => conservative_braking params track e hBounds _ s hs)
    (fun p v ab hInv htest al _ hal => conservative_free params track hT e al
      (params.amax + params.ms) p v hBounds hInv.1 hc
      (fun p' v' hv' => by linarith [acceleration_base_le params track hBounds al p' v' hv'])
      (by simpa [stopDistConservative, baseUpperVelocity] using htest))
  rintro ⟨k, c, ⟨p, v, ab⟩, t⟩ ⟨hv, hab, hMargin⟩ y hy
  have hd : 0 < 2 * (params.bmax - params.ms) := by positivity
  have hm := (div_lt_iff₀ hd).mp hMargin
  have hInv := hSafety.ensures ⟨k, c, ⟨p, v, ab⟩, t⟩ ⟨hv, hab.le, by nlinarith⟩ y hy
  obtain ⟨k', c', ⟨p', v', ab'⟩, t'⟩ := y
  obtain ⟨-, -, hm'⟩ := hInv
  change 0 < e - p'
  nlinarith [sq_nonneg v']

/-- Theorem V.1: the slope-and-curve controller keeps the train within its movement authority. -/
theorem slope_safe (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    ∀ x : Config Unit Decision TrainState, Initial (brakeDistConservative params) e x.state →
      ∀ y ∈ SetM.run ((slope params track hT e).program x), WithinAuthority e y.state := by
  have hB := hBounds.1
  have hb := hB.2.2.2.2.2.2.1
  have hSafety := trainModel_safety params track hT (stopDistSlope params track) e
    (ConservativeInvariant params e)
    (fun s hs => conservative_braking params track e hB _ s hs)
    (fun p v ab hInv htest al _ hal => slope_free params track hT e hBounds al p v hal.le hInv.1
      htest)
  rintro ⟨k, c, ⟨p, v, ab⟩, t⟩ ⟨hv, hab, hMargin⟩ y hy
  have hd : 0 < 2 * (params.bmax - params.ms) := by positivity
  have hm := (div_lt_iff₀ hd).mp hMargin
  have hInv := hSafety.ensures ⟨k, c, ⟨p, v, ab⟩, t⟩ ⟨hv, hab.le, by nlinarith⟩ y hy
  obtain ⟨k', c', ⟨p', v', ab'⟩, t'⟩ := y
  obtain ⟨-, -, hm'⟩ := hInv
  change 0 < e - p'
  nlinarith [sq_nonneg v']

/-! ### The air-brake margin -/

/-- Braking while the air brakes build up (`abmax ≤ ab`) keeps the air-brake margin. -/
private theorem air_ramp_braking (params : Parameters) (track : Track) (e : ℝ)
    (domain : TrainState × ℝ → Prop) (hB : Bounds params track)
    (hdom : ∀ st : TrainState × ℝ, domain st → 0 ≤ st.1.v ∧ params.abmax ≤ st.1.ab) :
    Ensures (evolve (trainODE params track (-params.bmax) params.mp, timeODE) domain)
      (fun (s, _) => AirInvariant params e s) (fun (s, _) => AirInvariant params e s) := by
  have hb := hB.2.2.2.2.2.2.1
  have hm := hB.2.2.2.2.2.2.2.2.1
  have hmax := hB.2.2.2.2.2.2.2.1
  refine dC (dIle (fun ({ ab, .. }, _) => ab) (fun _ => params.mp) ?_ ?_ ?_) ?_
  · ode_deriv [trainODE]
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨-, hab, -⟩
    exact hab
  · intro _ _
    exact hm.le
  refine dC (dIlt (fun ({ p, v, ab }, _) => brakeDistAir params v (max ab params.abmax) + p - e)
    (fun ({ p, v, ab }, _) => Braking.speedGradient params v ab *
      acceleration params track (-params.bmax + max ab params.abmax) p v +
        Braking.airGradient params v ab * params.mp + v) ?_ ?_ ?_) ?_
  · intro path interval hODE hDomain t ht
    have hs := hODE.1 t ht
    have hp := OdeDeriv.hasDerivWithinAt_fst hs
    have hv := OdeDeriv.hasDerivWithinAt_fst (OdeDeriv.hasDerivWithinAt_snd hs)
    have ha := OdeDeriv.hasDerivWithinAt_snd (OdeDeriv.hasDerivWithinAt_snd hs)
    have hd := ((Braking.air_deriv params hv ha hb hm hmax
      (hdom _ (hDomain t ht).1).1 (hDomain t ht).2).add hp).sub_const e
    apply hd.congr_of_mem
    · intro u hu
      dsimp only
      rw [max_eq_left (hdom _ (hDomain u hu).1).2]
      rfl
    · exact ht
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨-, -, hMargin⟩
    exact hMargin
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨hd, hab⟩
    obtain ⟨hv, hsat⟩ := hdom _ hd
    dsimp only at hv hsat hab ⊢
    rw [max_eq_left hsat]
    have hf := Braking.air_facts params v ab hb hm hmax hv hab hsat
    have ha := acceleration_base_le params track hB (-params.bmax + ab) p v hv
    nlinarith [mul_nonneg hf.2.1 (show 0 ≤
      -(params.bmax - params.ms - ab) - acceleration params track (-params.bmax + ab) p v by
        linarith)]
  apply dW
  rintro ⟨⟨p, v, ab⟩, t⟩ ⟨⟨hd, hab⟩, hMargin⟩
  exact ⟨(hdom _ hd).1, hab, hMargin⟩

/-- Braking with saturated air brakes (`ab ≤ abmax`) keeps the air-brake margin. -/
private theorem air_saturated_braking (params : Parameters) (track : Track) (e : ℝ)
    (domain : TrainState × ℝ → Prop) (hB : Bounds params track)
    (hdom : ∀ st : TrainState × ℝ, domain st → 0 ≤ st.1.v ∧ st.1.ab ≤ params.abmax) :
    Ensures (evolve (trainODE params track (-params.bmax) params.mp, timeODE) domain)
      (fun (s, _) => AirInvariant params e s) (fun (s, _) => AirInvariant params e s) := by
  have hb := hB.2.2.2.2.2.2.1
  have hm := hB.2.2.2.2.2.2.2.2.1
  have hmax := hB.2.2.2.2.2.2.2.1
  have hfull : 0 < params.bmax - params.ms - params.abmax := by linarith
  refine dC (dIlt (fun ({ p, v, ab }, _) => brakeDistAir params v (max ab params.abmax) + p - e)
    (fun ({ p, v, ab }, _) => 2 * v *
      acceleration params track (-params.bmax + max ab params.abmax) p v /
        (2 * (params.bmax - params.ms - params.abmax)) + v) ?_ ?_ ?_) ?_
  · intro path interval hODE hDomain t ht
    have hs := hODE.1 t ht
    have hp := OdeDeriv.hasDerivWithinAt_fst hs
    have hv := OdeDeriv.hasDerivWithinAt_fst (OdeDeriv.hasDerivWithinAt_snd hs)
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
  · rintro ⟨⟨p, v, ab⟩, t⟩ ⟨-, -, hMargin⟩
    exact hMargin
  · rintro ⟨⟨p, v, ab⟩, t⟩ hd
    obtain ⟨hv, hsat⟩ := hdom _ hd
    dsimp only at hv hsat ⊢
    rw [max_eq_right hsat]
    have ha := acceleration_base_le params track hB (-params.bmax + params.abmax) p v hv
    have hdiv := (div_le_iff₀
      (show 0 < 2 * (params.bmax - params.ms - params.abmax) by positivity)).mpr
      (show 2 * v * acceleration params track (-params.bmax + params.abmax) p v ≤
          (-v) * (2 * (params.bmax - params.ms - params.abmax)) by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hv (show
          acceleration params track (-params.bmax + params.abmax) p v +
            (params.bmax - params.ms - params.abmax) ≤ 0 by linarith)])
    linarith
  apply dW
  rintro ⟨⟨p, v, ab⟩, t⟩ ⟨hd, hMargin⟩
  obtain ⟨hv, hsat⟩ := hdom _ hd
  exact ⟨hv, hsat.trans hmax.le, hMargin⟩

/-- While braking, the unsaturated air-brake acceleration falls at the rate `mp`. -/
private theorem airBrake_along (params : Parameters) (track : Track)
    (domain : TrainState × ℝ → Prop) (s₀ : TrainState × ℝ) (d : ℝ) (path : ℝ → TrainState × ℝ)
    (hEvolution : IsEvolution path
      (Evolvable.denotation (trainODE params track (-params.bmax) params.mp, timeODE))
      domain s₀ d) :
    ∀ t ∈ Set.Icc 0 d, (path t).1.ab = s₀.1.ab + params.mp * t := by
  intro t ht
  have hRate : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt (fun u => (path u).1.ab - params.mp * u) 0 (Set.Icc 0 t) u := by
    intro u hu
    have hInterval : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 d := Set.Icc_subset_Icc_right ht.2
    have h := (OdeDeriv.hasDerivWithinAt_snd (OdeDeriv.hasDerivWithinAt_snd
      (hEvolution.2.2.1 u (hInterval hu)))).mono hInterval
    have hSub := h.sub ((hasDerivWithinAt_id u (Set.Icc 0 t)).const_mul params.mp)
    convert hSub using 1
    · funext u
      simp [ODEState.toFields]
    · simp [trainODE, ODEState.toFields]
  have hConst := SemanticODE.preservedByDerivative_eq t ht.1 _ (fun _ => 0) hRate
    (fun _ _ => rfl)
  rw [hEvolution.1] at hConst
  linarith

/-- Braking keeps the air-brake margin: the flow is split at the time the air brakes
saturate. -/
private theorem air_braking (params : Parameters) (track : Track) (e : ℝ)
    (hB : Bounds params track) (period : PosReal) (s : TrainState)
    (hInv : AirInvariant params e s) :
    (trainPlant params track).StaysIn (AirInvariant params e) period () .brake s := by
  have hm := hB.2.2.2.2.2.2.2.2.1
  let domain : TrainState × ℝ → Prop := fun (s, t) =>
    t ≤ (period : ℝ) ∧ (trainPlant params track).domain () s
  have hSpeed : ∀ st, domain st → 0 ≤ st.1.v := by
    rintro ⟨⟨p, v, ab⟩, t⟩ ⟨-, hv⟩
    exact hv
  have hRamp := air_ramp_braking params track e
    (fun st => domain st ∧ params.abmax ≤ st.1.ab) hB
    (fun st h => ⟨hSpeed st h.1, h.2⟩)
  have hSaturated := air_saturated_braking params track e
    (fun st => domain st ∧ st.1.ab ≤ params.abmax) hB
    (fun st h => ⟨hSpeed st h.1, h.2⟩)
  unfold Plant.StaysIn
  rintro ⟨s₁, t₁⟩ ⟨rfl, rfl⟩ st hst
  obtain ⟨d, hd, path, hEvolution, rfl⟩ := (mem_evolve_iff _ _ _ _).mp hst
  have hAb := airBrake_along params track _ _ d path hEvolution
  by_cases hSat₀ : s₁.ab ≤ params.abmax
  · -- Already saturated: the whole flow is saturated braking.
    refine hSaturated (s₁, 0) hInv _ ((mem_evolve_iff _ _ _ _).mpr ⟨d, hd, path,
      ⟨hEvolution.1, fun t ht => ⟨hEvolution.2.1 t ht, ?_⟩, hEvolution.2.2⟩, rfl⟩)
    rw [hAb t ht]
    nlinarith [ht.1]
  · -- Still building up: saturation at `tₐ`, possibly after the flow ends.
    push Not at hSat₀
    set tₐ := (params.abmax - s₁.ab) / params.mp with htₐ
    have hRateₐ : params.mp * tₐ = params.abmax - s₁.ab := by
      rw [htₐ, ← mul_div_assoc]
      exact mul_div_cancel_left₀ _ hm.ne
    have hRampUntil : ∀ t, t ≤ tₐ → params.abmax ≤ s₁.ab + params.mp * t := by
      intro t ht
      nlinarith [mul_le_mul_of_nonpos_left ht hm.le]
    by_cases hShort : d ≤ tₐ
    · refine hRamp (s₁, 0) hInv _ ((mem_evolve_iff _ _ _ _).mpr ⟨d, hd, path,
        ⟨hEvolution.1, fun t ht => ⟨hEvolution.2.1 t ht, ?_⟩, hEvolution.2.2⟩, rfl⟩)
      rw [hAb t ht]
      exact hRampUntil t (ht.2.trans hShort)
    · push Not at hShort
      have htₐ₀ : 0 ≤ tₐ := by
        rw [htₐ]
        exact div_nonneg_of_nonpos (by linarith) hm.le
      have hSplit := ODEState.evolve_split_clocked (trainODE params track (-params.bmax) params.mp)
        (fun st => domain st ∧ params.abmax ≤ st.1.ab)
        (fun st => domain st ∧ st.1.ab ≤ params.abmax) (s₁, 0) d tₐ path
        hEvolution.1 hEvolution.2.2 ⟨htₐ₀, hShort.le⟩
        (fun t ht => ⟨hEvolution.2.1 t ⟨ht.1, ht.2.trans hShort.le⟩, by
          rw [hAb t ⟨ht.1, ht.2.trans hShort.le⟩]
          exact hRampUntil t ht.2⟩)
        (fun t ht => ⟨hEvolution.2.1 t ⟨htₐ₀.trans ht.1, ht.2⟩, by
          rw [hAb t ⟨htₐ₀.trans ht.1, ht.2⟩]
          nlinarith [mul_le_mul_of_nonpos_left ht.1 hm.le]⟩)
      exact hSaturated _ (hRamp (s₁, 0) hInv _ hSplit.1) _ hSplit.2

/-- Free driving after a test that leaves a free choice keeps the air-brake margin. -/
private theorem air_free (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) (al p₀ v₀ : ℝ) (hal : al ≤ params.amax) (hv₀ : 0 ≤ v₀)
    (hChoice : FreeChoice params track e p₀ v₀) :
    (trainPlant params track).StaysIn (AirInvariant params e) ⟨params.T, hT⟩ ()
      (.drive al) ⟨p₀, v₀, 0⟩ := by
  have hB := hBounds.1
  have hb := hB.2.2.2.2.2.2.1
  have hm := hB.2.2.2.2.2.2.2.2.1
  have hmax := hB.2.2.2.2.2.2.2.1
  obtain ⟨c, q, hq, hqc, hacc, hMargin⟩ := hChoice
  unfold Plant.StaysIn
  refine dC (track_free params track hBounds al q c p₀ v₀ hv₀ hal hq hqc (hacc al hal)) ?_
  apply dW
  rintro ⟨⟨p, v, ab⟩, t⟩ ⟨-, hab, ht₀, ht, hv, hvel, hpos⟩
  have hc : 0 ≤ c := hq.trans hqc
  have hvelT : v ≤ v₀ + q * params.T := hvel.trans (by gcongr)
  have hposT : p ≤ p₀ + v₀ * params.T + c / 2 * params.T ^ 2 := hpos.trans (by gcongr)
  have hUpper : 0 ≤ v₀ + q * params.T := add_nonneg hv₀ (mul_nonneg hq hT.le)
  have hD := Braking.air_mono params hb hm hmax hv hUpper hvelT
  refine ⟨hv, hab.le, ?_⟩
  dsimp only at hab hD
  rw [hab, max_eq_left hmax.le]
  linarith

/-- Safety from the air-brake margin, for every stopping test that leaves a free choice. -/
private theorem air_safe (params : Parameters) (track : Track) (hT : 0 < params.T)
    (stopDist : ℝ → ℝ → ℝ) (e : ℝ) (hBounds : TrackBounds params track)
    (hChoice : ∀ p v, 0 ≤ v → stopDist p v < e - p → FreeChoice params track e p v) :
    ∀ x : Config Unit Decision TrainState,
      Initial (fun v => brakeDistAir params v 0) e x.state →
        ∀ y ∈ SetM.run ((trainModel params track hT stopDist e).program x),
          WithinAuthority e y.state := by
  have hB := hBounds.1
  have hb := hB.2.2.2.2.2.2.1
  have hm := hB.2.2.2.2.2.2.2.2.1
  have hmax := hB.2.2.2.2.2.2.2.1
  have hSafety := trainModel_safety params track hT stopDist e (AirInvariant params e)
    (fun s hs => air_braking params track e hB _ s hs)
    (fun p v ab hInv htest al _ hal => air_free params track hT e hBounds al p v hal.le hInv.1
      (hChoice p v hInv.1 htest))
  rintro ⟨k, c, ⟨p, v, ab⟩, t⟩ ⟨hv, hab, hMargin⟩ y hy
  have hInit : AirInvariant params e ⟨p, v, ab⟩ := by
    refine ⟨hv, hab.le, ?_⟩
    dsimp only at hab hMargin ⊢
    rw [hab, max_eq_left hmax.le]
    linarith
  have hInv := hSafety.ensures ⟨k, c, ⟨p, v, ab⟩, t⟩ hInit y hy
  obtain ⟨k', c', ⟨p', v', ab'⟩, t'⟩ := y
  obtain ⟨hv', hab', hm'⟩ := hInv
  have hNonneg := (Braking.air_facts params v' (max ab' params.abmax) hb hm hmax hv'
    (max_le hab' hmax.le) (le_max_right _ _)).1
  change 0 < e - p'
  linarith

/-- Theorem V.2 with Model 2's dynamics: the air-brake controller keeps the train within its
movement authority. -/
theorem airBrake_safe (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    ∀ x : Config Unit Decision TrainState, Initial (fun v => brakeDistAir params v 0) e x.state →
      ∀ y ∈ SetM.run ((airBrake params track hT e).program x), WithinAuthority e y.state :=
  air_safe params track hT _ e hBounds fun p v hv htest =>
    air_free_choice params track e hBounds p v hv htest

/-- Theorem V.3 with Model 2's dynamics: the Taylor controller keeps the train within its
movement authority. -/
theorem taylor_safe (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    ∀ x : Config Unit Decision TrainState, Initial (fun v => brakeDistAir params v 0) e x.state →
      ∀ y ∈ SetM.run ((taylor params track hT e).program x), WithinAuthority e y.state :=
  air_safe params track hT _ e hBounds fun p v hv htest =>
    taylor_free_choice params track e hBounds p v hv htest

/-- Corollary VI.1: the freight train controller keeps the train within its movement authority.
As in `Challenge.lean`, the bounds and the initial margin are assumed for the instantiated
model. -/
theorem freight_safe (freight : Freight) (params : Parameters) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds (freight.parameters params) freight.track) :
    ∀ x : Config Unit Decision TrainState,
      Initial (fun v => brakeDistAir (freight.parameters params) v 0) e x.state →
        ∀ y ∈ SetM.run ((EMSOFT22.Structured.freight freight params hT e).program x),
          WithinAuthority e y.state :=
  taylor_safe (freight.parameters params) freight.track hT e hBounds

/-! ## Runs continue

A run from an initial state can always go on: from any state with `0 ≤ v` the train brakes
until it stops or a period has passed, and a stopped train then holds for a period, so some run
gains a period (`gain_period`). This needs a braking flow, a solution of the braking ODE until
the train stops (`braking_flow`). Picard-Lindelöf gives one for the ODE with the speed clamped to
`[0, V]` and the curve acceleration clamped to `≥ -M`; along the solution the clamps do nothing.

The track must change gradually (`GradualTrack`): Picard-Lindelöf needs Lipschitz track maps.
`Bounds` alone admits track maps for which the braking ODE has no solution of positive length
from a moving train (a slope that jumps between `0` and `ms` on every interval, since
`v' - resistance` would be a derivative without the intermediate value property); then time
cannot pass. This is not proved here.
-/

/-- Braking from a state with `0 ≤ v` on a track with gradual changes has a flow that lasts a
period or ends where the train stops. -/
private theorem braking_flow (params : Parameters) (track : Track) (hB : Bounds params track)
    (hG : GradualTrack params track) (p₀ v₀ ab₀ : ℝ) (hv : 0 ≤ v₀) :
    ∃ τ ∈ Set.Icc 0 params.T, ∃ traj : ℝ → TrainState,
      IsEvolution traj (Evolvable.denotation ((trainPlant params track).dynamics () .brake))
        ((trainPlant params track).domain ()) ⟨p₀, v₀, ab₀⟩ τ ∧
      (τ = params.T ∨ ∃ p ab, traj τ = ⟨p, 0, ab⟩) := by
  obtain ⟨_, hbmax, ha1, ha2, hms, hT, hbms, habmax, hmp, hSlope, hCurve⟩ := hB
  obtain ⟨hSlopeLip, hCurveLip⟩ := hG
  -- A bound on the speed while braking, and on the curve acceleration on the way.
  set V := v₀ + |ab₀| * params.T with hV_def
  have hV : 0 ≤ V := by positivity
  set M := |track.curve p₀| + |params.ccft| * V * params.T with hM_def
  have hM : 0 ≤ M := by positivity
  -- The braking ODE with the speed clamped to `[0, V]` and the curve acceleration to `≥ -M`.
  let clamp : ℝ → ℝ := fun v => max 0 (min v V)
  have hClamp : ∀ v, 0 ≤ clamp v ∧ clamp v ≤ V :=
    fun v => ⟨le_max_left _ _, max_le hV (min_le_right _ _)⟩
  have hClampLip : ∀ v w, |clamp v - clamp w| ≤ |v - w| := by
    intro v w
    have h := ((LipschitzWith.id.min_const V).const_max 0).dist_le_mul v w
    simpa [Real.dist_eq, clamp] using h
  have hSqLip : ∀ v w, |clamp v ^ 2 - clamp w ^ 2| ≤ 2 * V * |v - w| := by
    intro v w
    obtain ⟨hv0, hvV⟩ := hClamp v
    obtain ⟨hw0, hwV⟩ := hClamp w
    have hFactor : clamp v ^ 2 - clamp w ^ 2 = (clamp v + clamp w) * (clamp v - clamp w) := by
      ring
    rw [hFactor, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) (hClampLip v w) (abs_nonneg _) (by positivity)
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x =>
    (clamp x.2, -params.bmax + max (ab₀ + params.mp * t) params.abmax + track.slope x.1 +
      resistance params (clamp x.2) + max (track.curve x.1) (-M))
  set K := |params.hmax| + |params.ccft| + 1 - params.a1 - 2 * params.a2 * V with hK_def
  have hK1 : 1 ≤ K := by
    have : 0 ≤ -params.a2 * V := mul_nonneg (by linarith) hV
    have := abs_nonneg params.hmax
    have := abs_nonneg params.ccft
    linarith
  have hK : 0 ≤ K := by linarith
  set L := V + params.bmax + |ab₀| - params.mp * params.T - params.abmax + params.ms -
    params.a1 * V - params.a2 * V ^ 2 + M with hL_def
  have hL : 0 ≤ L := by
    have h1 : 0 ≤ -params.mp * params.T := mul_nonneg (by linarith) hT.le
    have h2 : 0 ≤ -params.a1 * V := mul_nonneg (by linarith) hV
    have h3 : 0 ≤ -params.a2 * V ^ 2 := mul_nonneg (by linarith) (by positivity)
    have := abs_nonneg ab₀
    nlinarith
  have hLip : ∀ t, LipschitzWith ⟨K, hK⟩ (f t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    obtain ⟨p, v⟩ := x
    obtain ⟨q, w⟩ := y
    simp only [Prod.dist_eq, Real.dist_eq, f, resistance]
    change _ ≤ K * max |p - q| |v - w|
    set D := max |p - q| |v - w|
    have hP : |p - q| ≤ D := le_max_left _ _
    have hW : |v - w| ≤ D := le_max_right _ _
    have hD : 0 ≤ D := hP.trans' (abs_nonneg _)
    have h1 := hClampLip v w
    have h2 := hSqLip v w
    have h3 : |track.slope p - track.slope q| ≤ |params.hmax| * D :=
      (hSlopeLip p q).trans (mul_le_mul (le_abs_self _) hP (abs_nonneg _) (abs_nonneg _))
    have h4 : |max (track.curve p) (-M) - max (track.curve q) (-M)| ≤ |params.ccft| * D :=
      (abs_max_sub_max_le_abs _ _ _).trans ((hCurveLip p q).trans
        (mul_le_mul (le_abs_self _) hP (abs_nonneg _) (abs_nonneg _)))
    have h5 : |params.a1 * clamp v - params.a1 * clamp w| ≤ -params.a1 * D := by
      rw [← mul_sub, abs_mul, abs_of_neg ha1]
      exact mul_le_mul_of_nonneg_left (h1.trans hW) (by linarith)
    have h6 : |params.a2 * clamp v ^ 2 - params.a2 * clamp w ^ 2| ≤ -params.a2 * (2 * V * D) := by
      rw [← mul_sub, abs_mul, abs_of_neg ha2]
      exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hW (by positivity)))
        (by linarith)
    refine max_le ?_ ?_
    · calc |clamp v - clamp w| ≤ 1 * D := by linarith
        _ ≤ K * D := mul_le_mul_of_nonneg_right hK1 hD
    · have hSplit : -params.bmax + max (ab₀ + params.mp * t) params.abmax + track.slope p +
          (params.a1 * clamp v + params.a2 * clamp v ^ 2) + max (track.curve p) (-M) -
          (-params.bmax + max (ab₀ + params.mp * t) params.abmax + track.slope q +
          (params.a1 * clamp w + params.a2 * clamp w ^ 2) + max (track.curve q) (-M)) =
          (track.slope p - track.slope q) + (params.a1 * clamp v - params.a1 * clamp w) +
          (params.a2 * clamp v ^ 2 - params.a2 * clamp w ^ 2) +
          (max (track.curve p) (-M) - max (track.curve q) (-M)) := by ring
      rw [hSplit]
      have hKD : K * D = |params.hmax| * D + |params.ccft| * D + D + -params.a1 * D +
          -params.a2 * (2 * V * D) := by
        rw [hK_def]
        ring
      rw [hKD]
      obtain ⟨h3l, h3r⟩ := abs_le.mp h3
      obtain ⟨h4l, h4r⟩ := abs_le.mp h4
      obtain ⟨h5l, h5r⟩ := abs_le.mp h5
      obtain ⟨h6l, h6r⟩ := abs_le.mp h6
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Bounds on the clamped acceleration.
  have hAccBounds : ∀ t, 0 ≤ t → ∀ x : ℝ × ℝ,
      -(L - V) ≤ (f t x).2 ∧ (f t x).2 ≤ |ab₀| - (params.bmax - params.ms) := by
    intro t ht x
    obtain ⟨p, v⟩ := x
    obtain ⟨hc0, hcV⟩ := hClamp v
    have hmt : params.mp * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hmp.le ht
    have hAbUp : max (ab₀ + params.mp * t) params.abmax ≤ |ab₀| :=
      max_le (by linarith [le_abs_self ab₀]) (by linarith [abs_nonneg ab₀])
    have hAbLow : params.abmax ≤ max (ab₀ + params.mp * t) params.abmax := le_max_right _ _
    have hS := abs_le.mp (hSlope p)
    have hR1 : params.a1 * V ≤ params.a1 * clamp v := mul_le_mul_of_nonpos_left hcV ha1.le
    have hR2 : params.a1 * clamp v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha1.le hc0
    have hSq : clamp v ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hc0 hcV 2
    have hR3 : params.a2 * V ^ 2 ≤ params.a2 * clamp v ^ 2 := mul_le_mul_of_nonpos_left hSq ha2.le
    have hR4 : params.a2 * clamp v ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha2.le (sq_nonneg _)
    have hC1 : max (track.curve p) (-M) ≤ 0 := max_le (hCurve p) (by linarith)
    have hC2 : -M ≤ max (track.curve p) (-M) := le_max_right _ _
    have hmT : 0 ≤ -params.mp * params.T := mul_nonneg (by linarith) hT.le
    have := abs_nonneg ab₀
    simp only [f, resistance]
    constructor <;> linarith
  have hNorm : ∀ t ∈ Set.Icc 0 params.T, ∀ x : ℝ × ℝ, ‖f t x‖ ≤ L := by
    intro t ht x
    obtain ⟨hLow, hUp⟩ := hAccBounds t ht.1 x
    obtain ⟨hc0, hcV⟩ := hClamp x.2
    have h2 : 0 ≤ -params.a2 * V ^ 2 := mul_nonneg (by linarith) (by positivity)
    have h1 : 0 ≤ -params.a1 * V := mul_nonneg (by linarith) hV
    have hmT : 0 ≤ -params.mp * params.T := mul_nonneg (by linarith) hT.le
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  -- Picard-Lindelöf gives a solution of the clamped ODE for a period.
  have hPL : IsPicardLindelof f (tmin := 0) (tmax := params.T) ⟨0, le_rfl, hT.le⟩ (p₀, v₀)
      ⟨L * params.T, mul_nonneg hL hT.le⟩ 0 ⟨L, hL⟩ ⟨K, hK⟩ := by
    refine ⟨fun t _ => (hLip t).lipschitzOnWith, fun x _ => ?_, fun t ht x _ => hNorm t ht x, ?_⟩
    · obtain ⟨p, v⟩ := x
      refine Continuous.continuousOn ?_
      simp only [f]
      fun_prop
    · change L * max (params.T - 0) (0 - 0) ≤ L * params.T - 0
      simp [hT.le]
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change α 0 = (p₀, v₀) at hα0
  have hPosition : ∀ t ∈ Set.Icc 0 params.T,
      HasDerivWithinAt (fun s => (α s).1) (clamp (α t).2) (Set.Icc 0 params.T) t :=
    fun t ht => OdeDeriv.hasDerivWithinAt_fst (hα t ht)
  have hVelocity : ∀ t ∈ Set.Icc 0 params.T,
      HasDerivWithinAt (fun s => (α s).2) (f t (α t)).2 (Set.Icc 0 params.T) t :=
    fun t ht => OdeDeriv.hasDerivWithinAt_snd (hα t ht)
  -- While braking, the speed stays below `V`.
  have hSpeed : ∀ t ∈ Set.Icc 0 params.T, (α t).2 ≤ V := by
    have h := le_start_of_deriv_nonpos (fun s => (α s).2 - |ab₀| * s)
      (fun s => (f s (α s)).2 - |ab₀|) (fun s hs => by
        convert (hVelocity s hs).sub ((hasDerivWithinAt_id s _).const_mul |ab₀|) using 1
        · funext u
          simp
        · ring)
      (fun s hs => by linarith [(hAccBounds s hs.1 (α s)).2])
    intro t ht
    have h' := h t ht
    simp only [hα0, mul_zero, sub_zero] at h'
    have : |ab₀| * t ≤ |ab₀| * params.T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
    linarith
  -- The train moves forward, by at most `V * t`.
  have hAhead : ∀ t ∈ Set.Icc 0 params.T, p₀ ≤ (α t).1 := by
    have h := le_start_of_deriv_nonpos (fun s => -(α s).1) (fun s => -clamp (α s).2)
      (fun s hs => (hPosition s hs).neg) (fun s _ => by linarith [(hClamp (α s).2).1])
    intro t ht
    have h' := h t ht
    simp only [hα0] at h'
    linarith
  have hBehind : ∀ t ∈ Set.Icc 0 params.T, (α t).1 ≤ p₀ + V * params.T := by
    have h := le_start_of_deriv_nonpos (fun s => (α s).1 - V * s) (fun s => clamp (α s).2 - V)
      (fun s hs => by
        convert (hPosition s hs).sub ((hasDerivWithinAt_id s _).const_mul V) using 1
        · funext u
          simp
        · ring)
      (fun s _ => by linarith [(hClamp (α s).2).2])
    intro t ht
    have h' := h t ht
    simp only [hα0, mul_zero, sub_zero] at h'
    have : V * t ≤ V * params.T := mul_le_mul_of_nonneg_left ht.2 hV
    linarith
  -- So the curve acceleration stays above `-M`.
  have hCurveLow : ∀ t ∈ Set.Icc 0 params.T, -M ≤ track.curve (α t).1 := by
    intro t ht
    have hDist : |(α t).1 - p₀| ≤ V * params.T := by
      rw [abs_of_nonneg (by linarith [hAhead t ht])]
      linarith [hBehind t ht]
    have h1 := (hCurveLip (α t).1 p₀).trans
      (mul_le_mul (le_abs_self params.ccft) hDist (abs_nonneg _) (abs_nonneg _))
    have h2 := (abs_le.mp h1).1
    have h3 := neg_abs_le (track.curve p₀)
    rw [hM_def]
    linarith
  -- The speed stays nonnegative up to a stop or to the end of the period.
  obtain ⟨τ, hτ, hNonneg, hEnd⟩ := nonneg_until_zero hT.le (fun t => (α t).2)
    (fun t ht => (hVelocity t ht).continuousWithinAt) (by simp [hα0, hv])
  have hSub : Set.Icc 0 τ ⊆ Set.Icc 0 params.T := Set.Icc_subset_Icc_right hτ.2
  refine ⟨τ, hτ, fun t => ⟨(α t).1, (α t).2, ab₀ + params.mp * t⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [hα0]
  · exact hNonneg
  · intro t ht
    have hA := (hα t (hSub ht)).mono hSub
    have hab : HasDerivWithinAt (fun t => ab₀ + params.mp * t) params.mp (Set.Icc 0 τ) t := by
      simpa using ((hasDerivWithinAt_id t (Set.Icc 0 τ)).const_mul params.mp).const_add ab₀
    have hD := (OdeDeriv.hasDerivWithinAt_fst hA).prodMk
      ((OdeDeriv.hasDerivWithinAt_snd hA).prodMk hab)
    have hClampEq : clamp (α t).2 = (α t).2 := by
      change max 0 (min (α t).2 V) = (α t).2
      rw [min_eq_left (hSpeed t (hSub ht)), max_eq_right (hNonneg t ht)]
    have hCurveEq : max (track.curve (α t).1) (-M) = track.curve (α t).1 :=
      max_eq_left (hCurveLow t (hSub ht))
    convert hD using 1
    simp only [trainPlant, trainODE, acceleration, f, hClampEq, hCurveEq, ODEState.toFields,
      ODEState.ofFields]
  · rcases hEnd with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(α τ).1, ab₀ + params.mp * τ, by simp [h]⟩

/-- Braking is always possible. -/
private theorem brake_mem (params : Parameters) (stopDist : ℝ → ℝ → ℝ) (e p v : ℝ) :
    Decision.brake ∈ SetM.run (trainController params stopDist e p v) := by
  simp only [trainController, mem_run_bind, mem_run_choose, true_and]
  refine ⟨false, ?_⟩
  simp only [Bool.false_eq_true, ite_false, mem_run_bind, mem_run_choose, true_and]
  exact ⟨false, by simp⟩

/-- A stopped train may hold. -/
theorem hold_mem (params : Parameters) (stopDist : ℝ → ℝ → ℝ) (e p : ℝ) :
    Decision.hold ∈ SetM.run (trainController params stopDist e p 0) := by
  simp only [trainController, mem_run_bind, mem_run_choose, true_and]
  refine ⟨false, ?_⟩
  simp only [Bool.false_eq_true, ite_false, mem_run_bind, mem_run_choose, true_and]
  exact ⟨true, by simp⟩

/-- From every state of the domain, some run gains a period (`gain_of_rank`, with rank `0` for
a stopped train and `1` for a moving one): a stopped train holds for a period, and a moving train
brakes until it stops or a period has passed. -/
private theorem gain_period (params : Parameters) (track : Track) (hT : 0 < params.T)
    (stopDist : ℝ → ℝ → ℝ) (e : ℝ) (hB : Bounds params track) (hG : GradualTrack params track) :
    ∀ x : Config Unit Decision TrainState, (trainPlant params track).domain x.context x.state →
      ∃ y ∈ SetM.run ((trainModel params track hT stopDist e).program x),
        x.time + params.T ≤ y.time := by
  let m := trainModel params track hT stopDist e
  refine m.gain_of_rank (fun ⟨_, _, { v, .. }, _⟩ => if v = 0 then 0 else 1) ?_
  rintro ⟨⟨⟩, c, ⟨p₀, v₀, ab₀⟩, t₀⟩ hv
  by_cases hStopped : v₀ = 0
  · subst hStopped
    refine ⟨⟨(), .hold, ⟨p₀, 0, ab₀⟩, t₀ + params.T⟩, ?_, Or.inl le_rfl⟩
    refine m.mem_step_of_evolution _ (k := ()) (c := .hold) (traj := fun _ => ⟨p₀, 0, ab₀⟩) ?_ ?_
      hT.le le_rfl ⟨rfl, fun _ _ => le_rfl, fun t _ => ?_⟩
    · exact Set.mem_singleton _
    · exact hold_mem params stopDist e p₀
    · exact hasDerivWithinAt_const t _ _
  obtain ⟨τ, hτ, traj, hEvol, hEnd⟩ := braking_flow params track hB hG p₀ v₀ ab₀ hv
  refine ⟨⟨(), .brake, traj τ, t₀ + τ⟩, ?_, ?_⟩
  · refine m.mem_step_of_evolution _ (k := ()) (c := .brake) ?_ ?_ hτ.1 hτ.2 hEvol
    · exact Set.mem_singleton _
    · exact brake_mem params stopDist e p₀ v₀
  rcases hEnd with hFull | ⟨p, ab, hStop⟩
  · left
    simp [hFull]
  · right
    simp [hStop, hStopped]

/-- Every run from an initial state continues, on a track with gradual changes. -/
theorem trainModel_timeLockFree (params : Parameters) (track : Track) (hT : 0 < params.T)
    (stopDist : ℝ → ℝ → ℝ) (e : ℝ) (brakeDist : ℝ → ℝ) (hB : Bounds params track)
    (hG : GradualTrack params track) :
    ∀ x : Config Unit Decision TrainState, Initial brakeDist e x.state →
      ∀ y ∈ SetM.run ((trainModel params track hT stopDist e).program x),
        (trainModel params track hT stopDist e).TimeLockFree y := by
  intro x hx y hy
  let m := trainModel params track hT stopDist e
  have hStart : (trainPlant params track).domain x.context x.state := by
    obtain ⟨k, c, ⟨p, v, ab⟩, t⟩ := x
    exact hx.1
  have hDomain := m.program_invariant
    (fun z => (trainPlant params track).domain z.context z.state)
    (fun z _ => m.step_domain z) x hStart y hy
  refine m.timeLockFree_of_uniform hT (gain_period params track hT stopDist e hB hG) ?_
  intro k _ c _
  obtain ⟨k', c', ⟨p, v, ab⟩, t⟩ := y
  cases c <;> exact hDomain

/-! ## Verified claims -/

/-- For every braking distance, some configuration is initial and some is not within the
movement authority. -/
theorem initial_and_beyond (brakeDist : ℝ → ℝ) (e : ℝ) :
    ∃ x y : Config Unit Decision TrainState,
      Initial brakeDist e x.state ∧ ¬ WithinAuthority e y.state := by
  refine ⟨⟨(), .brake, ⟨e - (brakeDist 0 + 1), 0, 0⟩, 0⟩, ⟨(), .brake, ⟨e, 0, 0⟩, 0⟩, ?_, ?_⟩
  · dsimp only [Initial]
    exact ⟨le_rfl, rfl, by linarith⟩
  · simp [WithinAuthority]

/-- Theorem IV.1 as a verified claim, on a track with gradual changes. -/
theorem conservative_verified (params : Parameters) (track : Track) (hT : 0 < params.T)
    (e : ℝ) (hBounds : Bounds params track) (hGradual : GradualTrack params track) :
    (conservative params track hT e).Verified
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (post := fun x => WithinAuthority e x.state) where
  safe := conservative_safe params track hT e hBounds
  timeLockFree := trainModel_timeLockFree params track hT _ e _ hBounds hGradual
  nontrivial := initial_and_beyond _ e

/-- Theorem V.1 as a verified claim. -/
theorem slope_verified (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (slope params track hT e).Verified
      (pre := fun x => Initial (brakeDistConservative params) e x.state)
      (post := fun x => WithinAuthority e x.state) where
  safe := slope_safe params track hT e hBounds
  timeLockFree := by
    obtain ⟨hB, -, -, -, -, -, -, hGradual⟩ := hBounds
    exact trainModel_timeLockFree params track hT _ e _ hB hGradual
  nontrivial := initial_and_beyond _ e

/-- Theorem V.2 with Model 2's dynamics as a verified claim. -/
theorem airBrake_verified (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (airBrake params track hT e).Verified
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (post := fun x => WithinAuthority e x.state) where
  safe := airBrake_safe params track hT e hBounds
  timeLockFree := by
    obtain ⟨hB, -, -, -, -, -, -, hGradual⟩ := hBounds
    exact trainModel_timeLockFree params track hT _ e _ hB hGradual
  nontrivial := initial_and_beyond _ e

/-- Theorem V.3 with Model 2's dynamics as a verified claim. -/
theorem taylor_verified (params : Parameters) (track : Track) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds params track) :
    (taylor params track hT e).Verified
      (pre := fun x => Initial (fun v => brakeDistAir params v 0) e x.state)
      (post := fun x => WithinAuthority e x.state) where
  safe := taylor_safe params track hT e hBounds
  timeLockFree := by
    obtain ⟨hB, -, -, -, -, -, -, hGradual⟩ := hBounds
    exact trainModel_timeLockFree params track hT _ e _ hB hGradual
  nontrivial := initial_and_beyond _ e

/-- Corollary VI.1 as a verified claim. -/
theorem freight_verified (freight : Freight) (params : Parameters) (hT : 0 < params.T) (e : ℝ)
    (hBounds : TrackBounds (freight.parameters params) freight.track) :
    (EMSOFT22.Structured.freight freight params hT e).Verified
      (pre := fun x => Initial (fun v => brakeDistAir (freight.parameters params) v 0) e x.state)
      (post := fun x => WithinAuthority e x.state) where
  safe := freight_safe freight params hT e hBounds
  timeLockFree := by
    obtain ⟨hB, -, -, -, -, -, -, hGradual⟩ := hBounds
    exact trainModel_timeLockFree (freight.parameters params) freight.track hT _ e _ hB hGradual
  nontrivial := initial_and_beyond _ e

end

end EMSOFT22.Structured
