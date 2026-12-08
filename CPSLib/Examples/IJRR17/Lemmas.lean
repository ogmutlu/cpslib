import CPSLib.Examples.IJRR17.Defs
import CPSLib.Stdlib.Helpers
import CPSLib.Tactic.OdeDeriv

/-!
# Ground-Robot Obstacle Avoidance and Navigation (IJRR17): shared lemmas

Facts about the definitions of `CPSLib.Examples.IJRR17.Defs` that both proofs use. None of them
mentions a model: they are about distances in the plane, the clearance margins, the refined
obstacle of Model 5, and the flows of the ODEs of `Defs`.

- Distances: the archive writes distances and headings with squares (`distanceSq`,
  `UnitDirectionSq`); `norm_sub_pos_iff`, `lt_norm_sub_iff` and `unitDirection_iff` translate them
  to the Euclidean norm of the claims. A clearance in the infinity norm is witnessed by one signed
  coordinate (`signed_witness`, `signed_le_infNorm`), and gives a squared clearance
  (`clearance_sq`).
- Margins: `stoppingMargin` grows with the speed (`stoppingMargin_speed_mono`), the braking margin
  shrinks with the braking magnitude (`braking_margin_mono`), and `friendlyMargin` is nonnegative.
- Model 5: the refined obstacle can always brake to a stop within its speed bound
  (`obstacle_stop_run`), and from the clearance of passive-friendly safety it stops apart from the
  robot (`obstacle_friendly_stop`). These are the successful runs that the archive's diamond
  modalities ask for.
- Flows: the archive's stopping-distance, friendly-margin, orientation, remaining-reaction-time,
  waypoint and intersection invariants, each proved once for the ODE and evolution domain of its
  model (`passive_response_clearance`, `friendly_clearance`, `orientation_step`,
  `reaction_preserved`, `waypoint_phase`, `intersection_phase`). Signed differential margins
  combine the archive's exact-speed and displacement cuts. `Direct/Proof.lean` applies these
  invariants to the ODEs of the programs, `Structured/Proof.lean` to the flows of the hybrid
  models.
-/

noncomputable section

open CPSLib
open Std.WP

namespace IJRR17

/-! ## Distances -/

/-- Squared Euclidean separation, `‖p - o‖ ^ 2` (`norm_sub_sq`), as the archive writes it. -/
def distanceSq (p o : Vec2) : ℝ :=
  (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2

@[reducible]
def UnitDirectionSq (d : Vec2) : Prop := d 0 ^ 2 + d 1 ^ 2 = 1

theorem norm_sq_vec2 (v : Vec2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem norm_sub_sq (p o : Vec2) : ‖p - o‖ ^ 2 = distanceSq p o := by
  simp [norm_sq_vec2, distanceSq]

theorem norm_sub_pos_iff (p o : Vec2) : 0 < ‖p - o‖ ↔ 0 < distanceSq p o := by
  rw [← norm_sub_sq]
  exact ⟨fun h => by positivity, fun h => lt_of_le_of_ne (norm_nonneg _) fun h0 => by
    rw [← h0] at h; norm_num at h⟩

theorem lt_norm_sub_iff {c : ℝ} (hc : 0 ≤ c) (p o : Vec2) :
    c < ‖p - o‖ ↔ c ^ 2 < distanceSq p o := by
  rw [← norm_sub_sq]
  exact (sq_lt_sq₀ hc (norm_nonneg _)).symm

theorem unitDirection_iff (d : Vec2) : UnitDirection d ↔ UnitDirectionSq d := by
  rw [UnitDirection, UnitDirectionSq, ← norm_sq_vec2]
  exact ⟨fun h => by rw [h]; norm_num,
    fun h => (pow_eq_one_iff_of_nonneg (norm_nonneg d) two_ne_zero).mp h⟩

theorem signed_witness (c : ℝ) (q : Vec2) (h : c < infNorm q) :
    ∃ i : Fin 2, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ c < σ * q i := by
  simpa only [Fin.exists_fin_two, or_and_right, exists_or, exists_eq_left,
    one_mul, neg_one_mul, ← lt_max_iff, infNorm, abs_eq_max_neg] using h

theorem signed_le_infNorm (q : Vec2) (i : Fin 2) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    σ * q i ≤ infNorm q := by
  have hi : |q i| ≤ infNorm q := by fin_cases i <;> simp [infNorm]
  rcases hσ with rfl | rfl
  · simpa using (le_abs_self (q i)).trans hi
  · simpa using (neg_le_abs (q i)).trans hi

theorem signed_direction_nonneg (σ : ℝ) (i : Fin 2) (d : Vec2)
    (hσ : σ = 1 ∨ σ = -1) (hd : UnitDirectionSq d) : 0 ≤ σ * d i + 1 := by
  fin_cases i <;> rcases hσ with rfl | rfl <;>
    dsimp [UnitDirectionSq] at hd ⊢ <;> nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]

theorem infNorm_pos_iff_distanceSq (p o : Vec2) :
    0 < infNorm (p - o) ↔ 0 < distanceSq p o := by
  constructor
  · intro hnorm
    by_contra h
    have hx : p 0 - o 0 = 0 := by
      dsimp [distanceSq] at h
      nlinarith [sq_nonneg (p 1 - o 1), sq_nonneg (p 0 - o 0)]
    have hy : p 1 - o 1 = 0 := by
      dsimp [distanceSq] at h
      nlinarith [sq_nonneg (p 0 - o 0), sq_nonneg (p 1 - o 1)]
    simp [infNorm, hx, hy] at hnorm
  · intro hsep
    by_contra h
    have hz := max_le_iff.mp (le_of_not_gt h)
    dsimp at hz
    have hx := abs_nonpos_iff.mp hz.1
    have hy := abs_nonpos_iff.mp hz.2
    simp [distanceSq, hx, hy] at hsep

theorem velocity_component_bound (V σ : ℝ) (v : Vec2) (i : Fin 2)
    (hV : 0 ≤ V) (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2)
    (hσ : σ = 1 ∨ σ = -1) : 0 ≤ V - σ * v i := by
  fin_cases i <;> rcases hσ with rfl | rfl <;>
    dsimp at * <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

theorem clearance_sq (C : ℝ) (p o : Vec2) (hC : 0 ≤ C)
    (hgap : C < infNorm (p - o)) : C ^ 2 < distanceSq p o := by
  obtain ⟨i, σ, hσ, hmargin⟩ := signed_witness C (p - o) hgap
  fin_cases i <;> rcases hσ with rfl | rfl <;>
    dsimp [distanceSq] at * <;>
    nlinarith [sq_nonneg (p 0 - o 0), sq_nonneg (p 1 - o 1)]

theorem stopped_obstacle_separated (K : ℝ) (p o do_ : Vec2) (hd : UnitDirectionSq do_)
    (hgap : K ^ 2 < distanceSq p o) : 0 < distanceSq p (o + K • do_) := by
  by_contra h
  have hx : p 0 - (o + K • do_) 0 = 0 := by
    dsimp [distanceSq] at h ⊢
    nlinarith [sq_nonneg (p 1 - (o + K • do_) 1)]
  have hy : p 1 - (o + K • do_) 1 = 0 := by
    dsimp [distanceSq] at h ⊢
    nlinarith [sq_nonneg (p 0 - (o + K • do_) 0)]
  have hdist : distanceSq p o = K ^ 2 := by
    calc
      distanceSq p o = K ^ 2 * (do_ 0 ^ 2 + do_ 1 ^ 2) := by
        dsimp [distanceSq] at hx hy ⊢
        rw [show p 0 = o 0 + K * do_ 0 by linarith,
          show p 1 = o 1 + K * do_ 1 by linarith]
        ring
      _ = K ^ 2 := by rw [hd, mul_one]
  linarith

/-! ## Margins -/

theorem stoppingMargin_speed_mono (A b V ε s sm : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (hV : 0 ≤ V) (hε : 0 ≤ ε) (hs : 0 ≤ s) (hsm : s ≤ sm) :
    stoppingMargin A b V ε s ≤ stoppingMargin A b V ε sm := by
  unfold stoppingMargin stopDist
  gcongr

theorem braking_margin_mono (b₁ b₂ V s : ℝ) (hb₁ : 0 < b₁) (hbb : b₁ ≤ b₂)
    (hV : 0 ≤ V) (hs : 0 ≤ s) :
    stopDist b₂ s + V * s / b₂ ≤ stopDist b₁ s + V * s / b₁ := by
  unfold stopDist
  gcongr

theorem friendlyMargin_nonneg {bo τ V : ℝ} (hbo : 0 < bo) (hτ : 0 ≤ τ) (hV : 0 ≤ V) :
    0 ≤ friendlyMargin bo τ V :=
  add_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (mul_nonneg hτ hV)

/-! ## Model 5: the refined obstacle stops

Successful finite runs of `obstacleProg`, one cycle at a time (`obstacleStep`). -/

noncomputable def obstacleStep (bo V ε : ℝ) (do_ : Vec2) (st : Vec2 × ℝ) : SetM (Vec2 × ℝ) := do
  let ao ← chooseFrom {ao : ℝ | -bo ≤ ao ∧ st.2 + ao * ε ≤ V}
  let (res, _t) ← evolve (obstacleODE do_ ao, timeODE) (obstacleDomain ε) (st, 0)
  return res

theorem obstacle_eq_loop (bo V ε : ℝ) (do_ o : Vec2) (so : ℝ) :
    obstacleProg bo V ε do_ o so = finiteLoop (obstacleStep bo V ε do_) (o, so) := by
  unfold obstacleProg finiteLoop
  simp only [← forIn_range_repeat]
  simp only [obstacleStep, bind_assoc, pure_bind, Prod.mk.eta, bind_pure]

theorem obstacle_brake_evolution (bo ε so T : ℝ) (do_ o : Vec2)
    (hbo : 0 < bo) (hT : 0 ≤ T) (hTε : T ≤ ε) (hstop : 0 ≤ so - bo * T) :
    ((o + (so * T - bo / 2 * T ^ 2) • do_, so - bo * T), T) ∈
      SetM.run (evolve (obstacleODE do_ (-bo), timeODE) (obstacleDomain ε) ((o, so), 0)) := by
  apply SemanticODE.mem_evolveSemantic _ (obstacleDomain ε) ((o, so), 0) T
    (fun t => ((o + (so * t - bo / 2 * t ^ 2) • do_, so - bo * t), t)) hT
  constructor
  · simp
  · constructor
    · intro t ht
      exact ⟨by nlinarith [ht.2], ht.2.trans hTε⟩
    · constructor
      · intro t ht
        have hq : HasDerivAt (fun τ : ℝ => so * τ - bo / 2 * τ ^ 2) (so - bo * t) t := by
          convert ((hasDerivAt_id t).const_mul so).sub
            (((hasDerivAt_id t).pow 2).const_mul (bo / 2)) using 1
          · rfl
          · dsimp
            ring
        have hx := (hasDerivAt_const t o).add (hq.smul_const do_)
        have hs := (hasDerivAt_const t so).sub ((hasDerivAt_id t).const_mul bo)
        simpa [obstacleODE] using (hx.prodMk hs).hasDerivWithinAt (s := Set.Icc 0 T)
      · intro t ht
        exact (hasDerivAt_id t).hasDerivWithinAt

theorem obstacle_brake_step (bo V ε so T : ℝ) (do_ o : Vec2)
    (hbo : 0 < bo) (hε : 0 ≤ ε) (hV : so ≤ V)
    (hT : 0 ≤ T) (hTε : T ≤ ε) (hstop : 0 ≤ so - bo * T) :
    (o + (so * T - bo / 2 * T ^ 2) • do_, so - bo * T) ∈
      SetM.run (obstacleStep bo V ε do_ (o, so)) := by
  unfold obstacleStep
  apply mem_run_bind_of (x := -bo) (show -bo ∈ {ao : ℝ | -bo ≤ ao ∧ so + ao * ε ≤ V} from
    ⟨le_rfl, by nlinarith⟩)
  apply mem_run_bind_of (x := ((o + (so * T - bo / 2 * T ^ 2) • do_, so - bo * T), T))
    (obstacle_brake_evolution bo ε so T do_ o hbo hT hTε hstop)
  exact Set.mem_singleton _

theorem obstacle_brake_reach (bo V ε : ℝ) (do_ : Vec2) (hbo : 0 < bo) (hε : 0 < ε)
    (n : ℕ) : ∀ (o : Vec2) (so : ℝ), 0 ≤ so → so ≤ V → so ≤ (n : ℝ) * bo * ε →
      Reach (obstacleStep bo V ε do_) (o, so) (o + stopDist bo so • do_, 0) := by
  induction n with
  | zero =>
    intro o so hs hV hn
    have hzero : so = 0 := by norm_num at hn; linarith
    simpa [hzero, stopDist] using reach_refl (obstacleStep bo V ε do_) (o, so)
  | succ n ih =>
    intro o so hs hV hn
    by_cases hshort : so ≤ bo * ε
    · have hTε : so / bo ≤ ε := (div_le_iff₀ hbo).mpr (by nlinarith)
      have hstop : so - bo * (so / bo) = 0 := by field_simp; ring
      have hdist : so * (so / bo) - bo / 2 * (so / bo) ^ 2 = stopDist bo so := by
        unfold stopDist
        field_simp
        ring
      have hstep := obstacle_brake_step bo V ε so (so / bo) do_ o hbo hε.le hV
        (div_nonneg hs hbo.le) hTε hstop.ge
      rw [hdist, hstop] at hstep
      exact reach_prepend _ _ _ _ hstep (reach_refl _ _)
    · have hsnext : 0 ≤ so - bo * ε := by linarith
      have hVnext : so - bo * ε ≤ V := by nlinarith
      have hnnext : so - bo * ε ≤ (n : ℝ) * bo * ε := by
        push_cast at hn
        nlinarith
      have hstep := obstacle_brake_step bo V ε so ε do_ o hbo hε.le hV hε.le le_rfl hsnext
      have hrec := ih (o + (so * ε - bo / 2 * ε ^ 2) • do_) (so - bo * ε) hsnext hVnext hnnext
      have hdist : so * ε - bo / 2 * ε ^ 2 + stopDist bo (so - bo * ε) = stopDist bo so := by
        unfold stopDist
        field_simp
        ring
      rw [add_assoc, ← add_smul, hdist] at hrec
      exact reach_prepend _ _ _ _ hstep hrec

theorem obstacle_stop_run (bo V ε : ℝ) (do_ o : Vec2) (so : ℝ)
    (hbo : 0 < bo) (hε : 0 < ε) (hs : 0 ≤ so) (hV : so ≤ V) :
    (o + stopDist bo so • do_, 0) ∈ SetM.run (obstacleProg bo V ε do_ o so) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (so / (bo * ε))
  have hcap : so ≤ (n : ℝ) * bo * ε := by
    have h := (div_lt_iff₀ (mul_pos hbo hε)).mp hn
    nlinarith
  rw [obstacle_eq_loop]
  exact reach_run _ _ _ (obstacle_brake_reach bo V ε do_ hbo hε n o so hs hV hcap)

theorem obstacle_friendly_stop (bo τ V ε : ℝ) (p o v do_ : Vec2) (so : ℝ)
    (hbo : 0 < bo) (hτ : 0 ≤ τ) (hV : 0 ≤ V) (hε : 0 < ε)
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2) (hs : 0 ≤ so)
    (hsq : so ^ 2 = v 0 ^ 2 + v 1 ^ 2) (hcons : so • do_ = v)
    (hgap : friendlyMargin bo τ V ^ 2 < distanceSq p o) :
    ∃ res ∈ SetM.run (obstacleProg bo V ε do_ o so), 0 < distanceSq p res.1 ∧ res.2 = 0 := by
  have hsoV : so ≤ V := by nlinarith
  apply Exists.intro (o + stopDist bo so • do_, 0)
  apply And.intro (obstacle_stop_run bo V ε do_ o so hbo hε hs hsoV)
  apply And.intro ?_ rfl
  by_cases hzero : so = 0
  · simp [hzero, stopDist]
    nlinarith [sq_nonneg (friendlyMargin bo τ V)]
  · have hc₀ := congrArg (fun u : Vec2 => u 0) hcons
    have hc₁ := congrArg (fun u : Vec2 => u 1) hcons
    have hmul : so ^ 2 * (do_ 0 ^ 2 + do_ 1 ^ 2 - 1) = 0 := by
      dsimp at hc₀ hc₁
      nlinarith [congrArg (fun x : ℝ => x ^ 2) hc₀, congrArg (fun x : ℝ => x ^ 2) hc₁]
    have hd : UnitDirectionSq do_ := sub_eq_zero.mp
      ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hzero))
    have hK : 0 ≤ stopDist bo so := div_nonneg (sq_nonneg so) (by positivity)
    have hmono : stopDist bo so ≤ stopDist bo V := by unfold stopDist; gcongr
    have hC : stopDist bo so ≤ friendlyMargin bo τ V := by
      dsimp [friendlyMargin, stopDist] at hmono ⊢
      linarith [mul_nonneg hτ hV]
    exact stopped_obstacle_separated (stopDist bo so) p o do_ hd (by nlinarith)

/-! ## Flows

Invariants of the flows of `Defs`: the archive's stopping-distance, friendly-margin, orientation,
remaining-reaction-time, waypoint and intersection invariants, each proved once for the ODE
and evolution domain of its model. Both proofs apply them to the flows of their models. -/

/-- `PassiveSafe` in polynomial form. -/
@[reducible]
def PassiveSafeSq (p o : Vec2) (s : ℝ) : Prop := 0 < s → 0 < distanceSq p o

@[reducible] def ClearanceGuard (A b V ε : ℝ) (p o : Vec2) (s : ℝ) : Prop :=
  stoppingMargin A b V ε s < infNorm (p - o)

@[reducible]
def StaticInv (b : ℝ) (p d o : Vec2) (s : ℝ) : Prop :=
  0 ≤ s ∧ UnitDirectionSq d ∧ stopDist b s < infNorm (p - o)

theorem static_separated (b : ℝ) (hb : 0 < b) (p d o : Vec2) (s : ℝ) :
    StaticInv b p d o s → 0 < distanceSq p o := by
  rintro ⟨hs, hd, hclear⟩
  have hnorm : 0 < infNorm (p - o) :=
    lt_of_le_of_lt (div_nonneg (sq_nonneg s) (by positivity)) hclear
  by_contra h
  have hx : p 0 - o 0 = 0 := by
    dsimp [distanceSq] at h
    nlinarith [sq_nonneg (p 1 - o 1), sq_nonneg (p 0 - o 0)]
  have hy : p 1 - o 1 = 0 := by
    dsimp [distanceSq] at h
    nlinarith [sq_nonneg (p 0 - o 0), sq_nonneg (p 1 - o 1)]
  simp [infNorm, hx, hy] at hnorm

noncomputable def directionEnergy : (Vec2 × Vec2 × ℝ × ℝ × Vec2) × ℝ → ℝ :=
  fun ((_p, d, _s, _ω, _o), _t) => d 0 ^ 2 + d 1 ^ 2 - 1

noncomputable def signedBrake (b σ : ℝ) (i : Fin 2) :
    (Vec2 × Vec2 × ℝ × ℝ × Vec2) × ℝ → ℝ :=
  fun ((p, _d, s, _ω, o), _t) => σ * (p i - o i) - stopDist b s

noncomputable def signedResponse (A b ε σ : ℝ) (i : Fin 2) :
    (Vec2 × Vec2 × ℝ × ℝ × Vec2) × ℝ → ℝ :=
  fun ((p, d, s, ω, o), t) => signedBrake b σ i ((p, d, s, ω, o), t) -
    (A / b + 1) * (A / 2 * (ε - t) ^ 2 + (ε - t) * s)

theorem directionEnergy_hasPrime (a r : ℝ) (D) :
    HasPrime (Evolvable.denotation (motionODE a r 0, timeODE)) D directionEnergy (fun _ => 0) := by
  ode_deriv [directionEnergy, motionODE, robotMotionODE, timeODE, perp]

theorem signedBrake_hasPrime (a b r σ : ℝ) (i : Fin 2) (D) :
    HasPrime (Evolvable.denotation (motionODE a r 0, timeODE)) D (signedBrake b σ i)
      (fun ((_p, d, s, _ω, _o), _t) => s * (σ * d i - a / b)) := by
  ode_deriv [signedBrake, stopDist, motionODE, robotMotionODE, timeODE]

theorem signedResponse_hasPrime (A b ε r σ : ℝ) (i : Fin 2) (D) :
    HasPrime (Evolvable.denotation (motionODE A r 0, timeODE)) D (signedResponse A b ε σ i)
      (fun ((_p, d, s, _ω, _o), _t) => s * (σ * d i + 1)) := by
  ode_deriv [signedResponse, signedBrake, stopDist, motionODE, robotMotionODE, timeODE]

theorem unit_preserved (a r ε : ℝ) :
    (fun ((_p, d, _s, _ω, _o), _t) => UnitDirectionSq d)
    [[evolve (motionODE a r 0, timeODE) (domain ε)]]
    (fun ((_p, d, _s, _ω, _o), _t) => UnitDirectionSq d) := by
  simpa only [directionEnergy, sub_eq_zero, UnitDirectionSq] using
    (dIeq (ode := (motionODE a r 0, timeODE)) (domain := domain ε)
      (pre := fun ((_p, d, _s, _ω, _o), _t) => UnitDirectionSq d)
      directionEnergy (fun _ => 0) (directionEnergy_hasPrime a r _)
      (fun _ h => sub_eq_zero.mpr h) (fun _ _ => rfl))

theorem response_signed (b ε a r σ : ℝ) (i : Fin 2) (hb : 0 < b)
    (ha : a = -b ∨ 0 ≤ a) (hσ : σ = 1 ∨ σ = -1) :
    (fun ((p, d, s, _ω, o), t) =>
      t = 0 ∧ UnitDirectionSq d ∧ stoppingMargin a b 0 ε s < σ * (p i - o i))
    [[evolve (motionODE a r 0, timeODE) (domain ε)]]
    (fun ((p, d, s, _ω, o), _t) =>
      0 ≤ s ∧ UnitDirectionSq d ∧ stopDist b s < σ * (p i - o i)) := by
  apply dC (cut := fun ((_p, d, _s, _ω, _o), _t) => UnitDirectionSq d)
  · exact fun st h => unit_preserved a r ε st h.2.1
  · rintro ⟨⟨p₀, d₀, s₀, ω₀, o₀⟩, t₀⟩ ⟨rfl, hunit, hmargin⟩
      ⟨⟨p, d, s, ω, o⟩, t⟩ hrun
    have hstart : 0 < signedResponse a b ε σ i ((p₀, d₀, s₀, ω₀, o₀), 0) := by
      dsimp [signedResponse, signedBrake, stoppingMargin, stopDist] at hmargin ⊢
      simp only [zero_mul, zero_div, add_zero, sub_zero] at hmargin ⊢
      linarith
    have hend := dIgt (ode := (motionODE a r 0, timeODE))
      (domain := fun st => domain ε st ∧ UnitDirectionSq st.1.2.1)
      (pre := fun st => 0 < signedResponse a b ε σ i st)
      (signedResponse a b ε σ i) (fun ((_p, d, s, _ω, _o), _t) => s * (σ * d i + 1))
      (signedResponse_hasPrime a b ε r σ i _)
      (fun _ h => h)
      (fun st h => mul_nonneg h.1.2 (signed_direction_nonneg σ i st.1.2.1 hσ h.2))
      ((p₀, d₀, s₀, ω₀, o₀), 0) hstart ((p, d, s, ω, o), t) hrun
    have hdom : domain ε ((p, d, s, ω, o), t) ∧ UnitDirectionSq d :=
      dW (ode := (motionODE a r 0, timeODE))
        (domain := fun st => domain ε st ∧ UnitDirectionSq st.1.2.1)
        (pre := fun _ => True) (fun _ h => h)
        ((p₀, d₀, s₀, ω₀, o₀), 0) trivial ((p, d, s, ω, o), t) hrun
    have hreserve : 0 ≤ (a / b + 1) * (a / 2 * (ε - t) ^ 2 + (ε - t) * s) :=
      ha.elim (fun heq => by simp [heq, hb.ne'])
        (fun ha => mul_nonneg (add_nonneg (div_nonneg ha hb.le) (by norm_num))
          (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
            (mul_nonneg (sub_nonneg.mpr hdom.1.1) hdom.1.2)))
    exact ⟨hdom.1.2, hdom.2, by dsimp [signedResponse, signedBrake] at hend; linarith⟩

theorem response_clearance (b ε a r : ℝ) (hb : 0 < b) (ha : a = -b ∨ 0 ≤ a)
    (p d o : Vec2) (s ω : ℝ) (hd : UnitDirectionSq d)
    (hsafe : ClearanceGuard a b 0 ε p o s) :
    ∀ res ∈ SetM.run (evolve (motionODE a r 0, timeODE) (domain ε) ((p, d, s, ω, o), 0)),
      let ((pr, dr, sr, _ω, or_), _t) := res
      StaticInv b pr dr or_ sr := by
  obtain ⟨i, σ, hσ, hmargin⟩ := signed_witness (stoppingMargin a b 0 ε s) (p - o) hsafe
  rintro ⟨⟨pr, dr, sr, ωr, or_⟩, t⟩ hrun
  have h := response_signed b ε a r σ i hb ha hσ ((p, d, s, ω, o), 0)
    ⟨rfl, hd, by simpa using hmargin⟩ ((pr, dr, sr, ωr, or_), t) hrun
  exact ⟨h.1, h.2.1, h.2.2.trans_le (by simpa using signed_le_infNorm (pr - or_) i σ hσ)⟩

@[reducible]
def PassiveInv (b V : ℝ) (p d o : Vec2) (s : ℝ) : Prop :=
  0 ≤ s ∧ UnitDirectionSq d ∧
    (0 < s → stopDist b s + V * s / b < infNorm (p - o))

noncomputable def passiveResponse (A b V ε σ : ℝ) (i : Fin 2) :
    (Vec2 × Vec2 × ℝ × ℝ × Vec2) × ℝ → ℝ :=
  fun ((p, _d, s, _ω, o), t) => σ * (p i - o i) - stopDist b s - V * s / b -
    (A / b + 1) * (A / 2 * (ε - t) ^ 2 + (ε - t) * (s + V))

theorem passiveResponse_hasPrime (A b V ε a r σ : ℝ) (hb : b ≠ 0)
    (v : Vec2) (i : Fin 2) (D) :
    HasPrime (Evolvable.denotation (motionODE a r v, timeODE)) D (passiveResponse A b V ε σ i)
      (fun ((_p, d, s, _ω, _o), t) =>
        s * (σ * d i + 1) + (V - σ * v i) +
          (A - a) / b * (s + V + (A + b) * (ε - t))) := by
  ode_deriv [passiveResponse, stopDist, motionODE, robotMotionODE, timeODE]
  field_simp
  ring

theorem motion_unit_preserved (a r ε : ℝ) (v : Vec2) :
    (fun ((_p, d, _s, _ω, _o), _t) => UnitDirectionSq d)
    [[evolve (motionODE a r v, timeODE) (domain ε)]]
    (fun ((_p, d, _s, _ω, _o), _t) => UnitDirectionSq d) := by
  have hderiv : HasPrime (Evolvable.denotation (motionODE a r v, timeODE)) (domain ε)
      directionEnergy (fun _ => 0) := by
    ode_deriv [directionEnergy, motionODE, robotMotionODE, timeODE, perp]
  simpa only [directionEnergy, sub_eq_zero, UnitDirectionSq] using
    (dIeq (ode := (motionODE a r v, timeODE)) (domain := domain ε)
      (pre := fun ((_p, d, _s, _ω, _o), _t) => UnitDirectionSq d)
      directionEnergy (fun _ => 0) hderiv
      (fun _ h => sub_eq_zero.mpr h) (fun _ _ => rfl))

theorem passive_response_signed (M b V ε a r σ : ℝ) (v : Vec2) (i : Fin 2)
    (hb : 0 < b) (hV : 0 ≤ V) (hM : M = -b ∨ 0 ≤ M) (ha : a ≤ M)
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2) (hσ : σ = 1 ∨ σ = -1) :
    (fun ((p, d, s, _ω, o), t) =>
      t = 0 ∧ UnitDirectionSq d ∧ stoppingMargin M b V ε s < σ * (p i - o i))
    [[evolve (motionODE a r v, timeODE) (domain ε)]]
    (fun ((p, d, s, _ω, o), _t) =>
      0 ≤ s ∧ UnitDirectionSq d ∧ stopDist b s + V * s / b < σ * (p i - o i)) := by
  apply dC (cut := fun ((_p, d, _s, _ω, _o), _t) => UnitDirectionSq d)
  · exact fun st h => motion_unit_preserved a r ε v st h.2.1
  · rintro ⟨⟨p₀, d₀, s₀, ω₀, o₀⟩, t₀⟩ ⟨rfl, hunit, hmargin⟩
      ⟨⟨p, d, s, ω, o⟩, t⟩ hrun
    have hstart : 0 < passiveResponse M b V ε σ i ((p₀, d₀, s₀, ω₀, o₀), 0) := by
      dsimp [passiveResponse, stoppingMargin] at hmargin ⊢
      simp only [sub_zero] at hmargin ⊢
      linarith
    have hMb : 0 ≤ M + b := hM.elim (fun h => by simp [h]) (fun h => by linarith)
    have hend := dIgt (ode := (motionODE a r v, timeODE))
      (domain := fun st => domain ε st ∧ UnitDirectionSq st.1.2.1)
      (pre := fun st => 0 < passiveResponse M b V ε σ i st)
      (passiveResponse M b V ε σ i)
      (fun ((_p, d, s, _ω, _o), t) => s * (σ * d i + 1) + (V - σ * v i) +
        (M - a) / b * (s + V + (M + b) * (ε - t)))
      (passiveResponse_hasPrime M b V ε a r σ hb.ne' v i _)
      (fun _ h => h)
      (fun st h => add_nonneg
        (add_nonneg (mul_nonneg h.1.2 (signed_direction_nonneg σ i st.1.2.1 hσ h.2))
          (velocity_component_bound V σ v i hV hv hσ))
        (mul_nonneg (div_nonneg (sub_nonneg.mpr ha) hb.le)
          (add_nonneg (add_nonneg h.1.2 hV)
            (mul_nonneg hMb (sub_nonneg.mpr h.1.1)))))
      ((p₀, d₀, s₀, ω₀, o₀), 0) hstart ((p, d, s, ω, o), t) hrun
    have hdom : domain ε ((p, d, s, ω, o), t) ∧ UnitDirectionSq d :=
      dW (ode := (motionODE a r v, timeODE))
        (domain := fun st => domain ε st ∧ UnitDirectionSq st.1.2.1)
        (pre := fun _ => True) (fun _ h => h)
        ((p₀, d₀, s₀, ω₀, o₀), 0) trivial ((p, d, s, ω, o), t) hrun
    have hreserve : 0 ≤ (M / b + 1) * (M / 2 * (ε - t) ^ 2 + (ε - t) * (s + V)) :=
      hM.elim (fun heq => by simp [heq, hb.ne'])
        (fun hM => mul_nonneg (add_nonneg (div_nonneg hM hb.le) (by norm_num))
          (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
            (mul_nonneg (sub_nonneg.mpr hdom.1.1) (add_nonneg hdom.1.2 hV))))
    exact ⟨hdom.1.2, hdom.2, by dsimp [passiveResponse] at hend; linarith⟩

theorem passive_response_clearance (M b V ε a r : ℝ) (hb : 0 < b) (hV : 0 ≤ V)
    (hM : M = -b ∨ 0 ≤ M) (ha : a ≤ M) (v p d o : Vec2) (s ω : ℝ)
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2) (hd : UnitDirectionSq d)
    (hsafe : ClearanceGuard M b V ε p o s) :
    ∀ res ∈ SetM.run (evolve (motionODE a r v, timeODE) (domain ε) ((p, d, s, ω, o), 0)),
      let ((pr, dr, sr, _ω, or_), _t) := res
      PassiveInv b V pr dr or_ sr := by
  obtain ⟨i, σ, hσ, hmargin⟩ := signed_witness (stoppingMargin M b V ε s) (p - o) hsafe
  rintro ⟨⟨pr, dr, sr, ωr, or_⟩, t⟩ hrun
  have h := passive_response_signed M b V ε a r σ v i hb hV hM ha hv hσ
    ((p, d, s, ω, o), 0) ⟨rfl, hd, by simpa using hmargin⟩
    ((pr, dr, sr, ωr, or_), t) hrun
  exact ⟨h.1, h.2.1, fun _ => h.2.2.trans_le
    (by simpa using signed_le_infNorm (pr - or_) i σ hσ)⟩

theorem stopped_passive (b V ε a r : ℝ) (v : Vec2) (ha : a ≤ 0) :
    (fun ((_p, d, s, _ω, _o), _t) => s = 0 ∧ UnitDirectionSq d)
    [[evolve (motionODE a r v, timeODE) (domain ε)]]
    (fun ((p, d, s, _ω, o), _t) => PassiveInv b V p d o s) := by
  have hderiv : HasPrime (Evolvable.denotation (motionODE a r v, timeODE)) (domain ε)
      (fun ((_p, _d, s, _ω, _o), _t) => s) (fun _ => a) := by
    ode_deriv [motionODE, robotMotionODE, timeODE]
  rintro ⟨⟨p₀, d₀, s₀, ω₀, o₀⟩, t₀⟩ ⟨hs₀, hd₀⟩ ⟨⟨p, d, s, ω, o⟩, t⟩ hrun
  have hs := dIle (ode := (motionODE a r v, timeODE)) (domain := domain ε)
    (pre := fun ((_p, _d, s, _ω, _o), _t) => s = 0)
    (fun ((_p, _d, s, _ω, _o), _t) => s) (fun _ => a) hderiv
    (fun _ h => h.le) (fun _ _ => ha)
    ((p₀, d₀, s₀, ω₀, o₀), t₀) hs₀ ((p, d, s, ω, o), t) hrun
  have hdom := dW (ode := (motionODE a r v, timeODE)) (domain := domain ε)
    (pre := fun _ => True) (fun _ h => h)
    ((p₀, d₀, s₀, ω₀, o₀), t₀) trivial ((p, d, s, ω, o), t) hrun
  have hd := motion_unit_preserved a r ε v
    ((p₀, d₀, s₀, ω₀, o₀), t₀) hd₀ ((p, d, s, ω, o), t) hrun
  exact ⟨hdom.2, hd, fun hpos => False.elim (not_lt_of_ge hs hpos)⟩

theorem passive_separated (b V : ℝ) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o : Vec2) (s : ℝ) : PassiveInv b V p d o s → PassiveSafeSq p o s := by
  rintro ⟨hs, hd, hclear⟩ hpos
  apply static_separated b hb p d o s
  exact ⟨hs, hd, lt_of_le_of_lt
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg hV hs) hb.le)) (hclear hpos)⟩

theorem location_safe (A b V ε Δp : ℝ) (p pm o : Vec2) (s : ℝ)
    (hΔ : 0 ≤ Δp) (hloc : distanceSq pm p ≤ Δp ^ 2)
    (hguard : stoppingMargin A b V ε s + Δp < infNorm (pm - o)) :
    ClearanceGuard A b V ε p o s := by
  obtain ⟨i, σ, hσ, hmargin⟩ := signed_witness (stoppingMargin A b V ε s + Δp) (pm - o) hguard
  have herr := velocity_component_bound Δp σ (pm - p) i hΔ
    (by simpa [distanceSq] using hloc) hσ
  have hle := signed_le_infNorm (p - o) i σ hσ
  dsimp at herr hmargin hle
  dsimp [ClearanceGuard]
  nlinarith

noncomputable def terminalSpeed (a ε : ℝ) :
    (Vec2 × Vec2 × ℝ × ℝ × Vec2) × ℝ → ℝ :=
  fun ((_p, _d, s, _ω, _o), t) => s + a * (ε - t)

theorem terminalSpeed_preserved (a r ε : ℝ) (v : Vec2) :
    (fun st => 0 ≤ terminalSpeed a ε st)
    [[evolve (motionODE a r v, timeODE) (domain ε)]]
    (fun st => 0 ≤ terminalSpeed a ε st) := by
  apply dIge (terminalSpeed a ε) (fun _ => 0)
  · ode_deriv [terminalSpeed, motionODE, robotMotionODE, timeODE]
  · exact fun _ h => h
  · exact fun _ _ => le_rfl

theorem actual_response_signed (b V ε a r σ : ℝ) (v : Vec2) (i : Fin 2)
    (hb : 0 < b) (hV : 0 ≤ V) (ha : -b ≤ a)
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2) (hσ : σ = 1 ∨ σ = -1) :
    (fun ((p, d, s, _ω, o), t) => t = 0 ∧ UnitDirectionSq d ∧
      0 ≤ s + a * ε ∧ stoppingMargin a b V ε s < σ * (p i - o i))
    [[evolve (motionODE a r v, timeODE) (domain ε)]]
    (fun ((p, d, s, _ω, o), _t) =>
      0 ≤ s ∧ UnitDirectionSq d ∧ stopDist b s + V * s / b < σ * (p i - o i)) := by
  apply dC (cut := fun st => UnitDirectionSq st.1.2.1 ∧ 0 ≤ terminalSpeed a ε st)
  · intro st h res hrun
    exact ⟨motion_unit_preserved a r ε v st h.2.1 res hrun,
      terminalSpeed_preserved a r ε v st
        (by rcases st with ⟨⟨p, d, s, ω, o⟩, t⟩; simpa [terminalSpeed, h.1] using h.2.2.1)
        res hrun⟩
  · rintro ⟨⟨p₀, d₀, s₀, ω₀, o₀⟩, t₀⟩ ⟨rfl, hunit, hbudget, hmargin⟩
      ⟨⟨p, d, s, ω, o⟩, t⟩ hrun
    have hstart : 0 < passiveResponse a b V ε σ i ((p₀, d₀, s₀, ω₀, o₀), 0) := by
      dsimp [passiveResponse, stoppingMargin] at hmargin ⊢
      simp only [sub_zero] at hmargin ⊢
      linarith
    have hprime : HasPrime (Evolvable.denotation (motionODE a r v, timeODE))
        (fun st => domain ε st ∧ UnitDirectionSq st.1.2.1 ∧ 0 ≤ terminalSpeed a ε st)
        (passiveResponse a b V ε σ i)
        (fun ((_p, d, s, _ω, _o), _t) => s * (σ * d i + 1) + (V - σ * v i)) := by
      simpa using passiveResponse_hasPrime a b V ε a r σ hb.ne' v i _
    have hend := dIgt (ode := (motionODE a r v, timeODE))
      (domain := fun st => domain ε st ∧ UnitDirectionSq st.1.2.1 ∧ 0 ≤ terminalSpeed a ε st)
      (pre := fun st => 0 < passiveResponse a b V ε σ i st)
      (passiveResponse a b V ε σ i)
      (fun ((_p, d, s, _ω, _o), _t) => s * (σ * d i + 1) + (V - σ * v i)) hprime
      (fun _ h => h)
      (fun st h => add_nonneg
        (mul_nonneg h.1.2 (signed_direction_nonneg σ i st.1.2.1 hσ h.2.1))
        (velocity_component_bound V σ v i hV hv hσ))
      ((p₀, d₀, s₀, ω₀, o₀), 0) hstart ((p, d, s, ω, o), t) hrun
    have hdom := dW (ode := (motionODE a r v, timeODE))
      (domain := fun st => domain ε st ∧ UnitDirectionSq st.1.2.1 ∧ 0 ≤ terminalSpeed a ε st)
      (pre := fun _ => True) (fun _ h => h)
      ((p₀, d₀, s₀, ω₀, o₀), 0) trivial ((p, d, s, ω, o), t) hrun
    have hcoeff : 0 ≤ a / b + 1 := by
      have hdiv : -1 ≤ a / b := (le_div_iff₀ hb).mpr (by linarith)
      linarith
    have hinner : 0 ≤ a / 2 * (ε - t) ^ 2 + (ε - t) * (s + V) := by
      have hbudget' := hdom.2.2
      dsimp [terminalSpeed] at hbudget'
      have hh : 0 ≤ ε - t := sub_nonneg.mpr hdom.1.1
      nlinarith [mul_nonneg hh (add_nonneg hbudget' hdom.1.2), mul_nonneg hh hV]
    have hreserve := mul_nonneg hcoeff hinner
    exact ⟨hdom.1.2, hdom.2.1, by dsimp [passiveResponse] at hend; linarith⟩

theorem actual_clearance (b V ε a r : ℝ) (hb : 0 < b) (hV : 0 ≤ V) (hε : 0 < ε)
    (ha : -b ≤ a) (v p d o : Vec2) (s ω : ℝ) (hs : 0 ≤ s)
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2) (hd : UnitDirectionSq d)
    (hsafe : actualMargin b V ε s a < infNorm (p - o)) :
    ∀ res ∈ SetM.run (evolve (motionODE a r v, timeODE) (domain ε) ((p, d, s, ω, o), 0)),
      let ((pr, dr, sr, _ω, or_), _t) := res
      PassiveInv b V pr dr or_ sr := by
  by_cases hbudget : 0 ≤ s + a * ε
  · rw [actualMargin, ite_eq_left hbudget] at hsafe
    obtain ⟨i, σ, hσ, hmargin⟩ := signed_witness (stoppingMargin a b V ε s) (p - o) hsafe
    rintro ⟨⟨pr, dr, sr, ωr, or_⟩, t⟩ hrun
    have h := actual_response_signed b V ε a r σ v i hb hV ha hv hσ
      ((p, d, s, ω, o), 0) ⟨rfl, hd, hbudget, by simpa using hmargin⟩
      ((pr, dr, sr, ωr, or_), t) hrun
    exact ⟨h.1, h.2.1, fun _ => h.2.2.trans_le
      (by simpa using signed_le_infNorm (pr - or_) i σ hσ)⟩
  · have ha0 : a < 0 := by nlinarith
    have hsafe' : ClearanceGuard a (-a) V ε p o s := by
      simp [actualMargin, hbudget] at hsafe
      simp only [neg_div] at hsafe
      simp [ClearanceGuard, stoppingMargin, stopDist, div_neg, ha0.ne, mul_neg]
      linarith
    rintro ⟨⟨pr, dr, sr, ωr, or_⟩, t⟩ hrun
    have h := passive_response_clearance a (-a) V ε a r (by linarith) hV
      (.inl (by ring)) le_rfl v p d o s ω hv hd hsafe' ((pr, dr, sr, ωr, or_), t) hrun
    exact ⟨h.1, h.2.1, fun hpos =>
      (braking_margin_mono (-a) b V sr (by linarith) (by linarith) hV h.1).trans_lt (h.2.2 hpos)⟩

theorem passiveResponse_preserved (M b V ε a r σ : ℝ) (v : Vec2) (i : Fin 2)
    (hb : 0 < b) (hV : 0 ≤ V) (hM : M = -b ∨ 0 ≤ M) (ha : a ≤ M)
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2) (hσ : σ = 1 ∨ σ = -1) :
    (fun st => UnitDirectionSq st.1.2.1 ∧ 0 < passiveResponse M b V ε σ i st)
    [[evolve (motionODE a r v, timeODE) (domain ε)]]
    (fun st => UnitDirectionSq st.1.2.1 ∧ 0 < passiveResponse M b V ε σ i st) := by
  apply dC (cut := fun st => UnitDirectionSq st.1.2.1)
  · exact fun st h => motion_unit_preserved a r ε v st h.1
  · intro st h res hrun
    have hdom := dW (ode := (motionODE a r v, timeODE))
      (domain := fun st => domain ε st ∧ UnitDirectionSq st.1.2.1)
      (pre := fun _ => True) (fun _ h => h) st trivial res hrun
    apply And.intro hdom.2
    apply dIgt (ode := (motionODE a r v, timeODE))
      (domain := fun st => domain ε st ∧ UnitDirectionSq st.1.2.1)
      (pre := fun st => 0 < passiveResponse M b V ε σ i st)
      (passiveResponse M b V ε σ i)
      (fun ((_p, d, s, _ω, _o), t) => s * (σ * d i + 1) + (V - σ * v i) +
        (M - a) / b * (s + V + (M + b) * (ε - t)))
      (passiveResponse_hasPrime M b V ε a r σ hb.ne' v i _)
      (fun _ h => h) ?_ st h.2 res hrun
    intro st h
    have hMb : 0 ≤ M + b := hM.elim (fun h => by simp [h]) (fun h => by linarith)
    exact add_nonneg
      (add_nonneg (mul_nonneg h.1.2 (signed_direction_nonneg σ i st.1.2.1 hσ h.2))
        (velocity_component_bound V σ v i hV hv hσ))
      (mul_nonneg (div_nonneg (sub_nonneg.mpr ha) hb.le)
        (add_nonneg (add_nonneg h.1.2 hV) (mul_nonneg hMb (sub_nonneg.mpr h.1.1))))

@[reducible]
def ReactionInv (A b V ε a : ℝ) (p d o : Vec2) (s ω t : ℝ) : Prop :=
  0 ≤ s ∧ UnitDirectionSq d ∧ t ≤ ε ∧
    ((a = -b ∧ (0 < s → stopDist b s + V * s / b < infNorm (p - o))) ∨
     (a = 0 ∧ s = 0) ∨
     (a = A ∧ ∃ i : Fin 2, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
       0 < passiveResponse A b V ε σ i ((p, d, s, ω, o), t)))

theorem reaction_passive (A b V ε a : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o : Vec2) (s ω t : ℝ) :
    ReactionInv A b V ε a p d o s ω t → PassiveInv b V p d o s := by
  rintro ⟨hs, hd, ht, h⟩
  apply And.intro hs (And.intro hd ?_)
  rcases h with ⟨_, hclear⟩ | ⟨_, rfl⟩ | ⟨_, i, σ, hσ, hmargin⟩
  · exact hclear
  · simp
  · intro _
    have hreserve : 0 ≤ (A / b + 1) * (A / 2 * (ε - t) ^ 2 + (ε - t) * (s + V)) :=
      mul_nonneg (add_nonneg (div_nonneg hA hb.le) (by norm_num))
        (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
          (mul_nonneg (sub_nonneg.mpr ht) (add_nonneg hs hV)))
    have hle := signed_le_infNorm (p - o) i σ hσ
    dsimp [passiveResponse] at hmargin
    dsimp at hle
    linarith

theorem speed_upper (a r ε smax : ℝ) (v : Vec2) (ha : a ≤ 0) :
    (fun ((_p, _d, s, _ω, _o), _t) => s ≤ smax)
    [[evolve (motionODE a r v, timeODE) (domain ε)]]
    (fun ((_p, _d, s, _ω, _o), _t) => s ≤ smax) := by
  have hderiv : HasPrime (Evolvable.denotation (motionODE a r v, timeODE)) (domain ε)
      (fun ((_p, _d, s, _ω, _o), _t) => s - smax) (fun _ => a) := by
    ode_deriv [motionODE, robotMotionODE, timeODE]
  simpa only [sub_nonpos] using
    (dIle (ode := (motionODE a r v, timeODE)) (domain := domain ε)
      (pre := fun ((_p, _d, s, _ω, _o), _t) => s ≤ smax)
      (fun ((_p, _d, s, _ω, _o), _t) => s - smax) (fun _ => a) hderiv
      (fun _ h => sub_nonpos.mpr h) (fun _ _ => ha))

theorem reaction_preserved (A b V ε a r : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (v : Vec2) (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2) :
    (fun ((p, d, s, ω, o), t) => ReactionInv A b V ε a p d o s ω t)
    [[evolve (motionODE a r v, timeODE) (domain ε)]]
    (fun ((p, d, s, ω, o), t) => ReactionInv A b V ε a p d o s ω t) := by
  rintro ⟨⟨p₀, d₀, s₀, ω₀, o₀⟩, t₀⟩ ⟨hs₀, hd₀, ht₀, hready⟩
    ⟨⟨p, d, s, ω, o⟩, t⟩ hrun
  have hdom := dW (ode := (motionODE a r v, timeODE)) (domain := domain ε)
    (pre := fun _ => True) (fun _ h => h)
    ((p₀, d₀, s₀, ω₀, o₀), t₀) trivial ((p, d, s, ω, o), t) hrun
  have hd := motion_unit_preserved a r ε v
    ((p₀, d₀, s₀, ω₀, o₀), t₀) hd₀ ((p, d, s, ω, o), t) hrun
  apply And.intro hdom.2 (And.intro hd (And.intro hdom.1 ?_))
  rcases hready with ⟨rfl, hclear⟩ | ⟨rfl, rfl⟩ | ⟨rfl, i, σ, hσ, hmargin⟩
  · have hclear' : 0 < s → stopDist b s + V * s / b < infNorm (p - o) := by
      by_cases hpos : 0 < s₀
      · obtain ⟨i, σ, hσ, hmargin⟩ := signed_witness (stopDist b s₀ + V * s₀ / b)
          (p₀ - o₀) (hclear hpos)
        have hstart : 0 < passiveResponse (-b) b V ε σ i ((p₀, d₀, s₀, ω₀, o₀), t₀) := by
          dsimp [passiveResponse]
          simp [hb.ne']
          dsimp at hmargin
          linarith
        have h := passiveResponse_preserved (-b) b V ε (-b) r σ v i hb hV
          (.inl rfl) le_rfl hv hσ ((p₀, d₀, s₀, ω₀, o₀), t₀) ⟨hd₀, hstart⟩
          ((p, d, s, ω, o), t) hrun
        intro _
        have hle := signed_le_infNorm (p - o) i σ hσ
        dsimp [passiveResponse] at h
        simp [hb.ne'] at h
        dsimp at hle
        linarith [h.2]
      · have h := speed_upper (-b) r ε 0 v (by linarith)
          ((p₀, d₀, s₀, ω₀, o₀), t₀) (le_of_not_gt hpos) ((p, d, s, ω, o), t) hrun
        exact fun hpos => False.elim (not_lt_of_ge h hpos)
    exact Or.inl ⟨rfl, hclear'⟩
  · have h := speed_upper 0 r ε 0 v le_rfl
      ((p₀, d₀, 0, ω₀, o₀), t₀) le_rfl ((p, d, s, ω, o), t) hrun
    exact Or.inr (Or.inl ⟨rfl, le_antisymm h hdom.2⟩)
  · exact Or.inr (Or.inr ⟨rfl, i, σ, hσ,
      (passiveResponse_preserved a b V ε a r σ v i hb hV (.inr hA) le_rfl hv hσ
        ((p₀, d₀, s₀, ω₀, o₀), t₀) ⟨hd₀, hmargin⟩ ((p, d, s, ω, o), t) hrun).2⟩)

def orientationProjection : (Vec2 × Vec2 × Vec2 × ℝ × ℝ × ℝ) × ℝ →
    (Vec2 × Vec2 × ℝ × ℝ × Vec2) × ℝ :=
  fun ((p, d, o, s, ω, _β), t) => ((p, d, s, ω, o), t)

theorem orientation_projection (a r ε : ℝ) (v p d o : Vec2) (s ω β t : ℝ) :
    ∀ res ∈ SetM.run (evolve (orientationODE a r v, timeODE) (orientationDomain ε)
      ((p, d, o, s, ω, β), t)),
      orientationProjection res ∈ SetM.run (evolve (motionODE a r v, timeODE) (domain ε)
        ((p, d, s, ω, o), t)) := by
  exact (evolveSemantic_spec (Evolvable.denotation (orientationODE a r v, timeODE))
    (orientationDomain ε) ((p, d, o, s, ω, β), t)).le_wp (by
    intro T hT path hevol
    apply SemanticODE.mem_evolveSemantic _ (domain ε) ((p, d, s, ω, o), t) T
      (fun τ => orientationProjection (path τ)) hT
    apply And.intro (congrArg orientationProjection hevol.1)
    apply And.intro (fun τ hτ => hevol.2.1 τ hτ)
    constructor
    · intro τ hτ
      have h := hevol.2.2.1 τ hτ
      exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.snd.fst.prodMk
        (h.snd.snd.snd.snd.fst.prodMk h.snd.snd.fst)))
    · exact hevol.2.2.2
  )

noncomputable def curveError (r : ℝ) : (Vec2 × Vec2 × Vec2 × ℝ × ℝ × ℝ) × ℝ → ℝ :=
  fun ((_p, _d, _o, s, ω, _β), _t) => r * ω - s

theorem orientation_curve (a r ε : ℝ) (v : Vec2) (hr : r ≠ 0) :
    (fun st => curveError r st = 0)
    [[evolve (orientationODE a r v, timeODE) (orientationDomain ε)]]
    (fun st => curveError r st = 0) := by
  apply dIeq (curveError r) (fun _ => 0)
  · ode_deriv [curveError, orientationODE, timeODE]
    field_simp
    ring
  · exact fun _ h => h
  · exact fun _ _ => rfl

noncomputable def angularResponse (M b ε γ r σ : ℝ) :
    (Vec2 × Vec2 × Vec2 × ℝ × ℝ × ℝ) × ℝ → ℝ :=
  fun ((_p, _d, _o, s, _ω, β), t) => γ * |r| - σ * r * β - stopDist b s -
    (M / b + 1) * (M / 2 * (ε - t) ^ 2 + (ε - t) * s)

theorem angularResponse_hasPrime (M b ε γ r σ : ℝ) (v : Vec2) (D) :
    HasPrime (Evolvable.denotation (orientationODE M r v, timeODE)) D
      (angularResponse M b ε γ r σ)
      (fun ((_p, _d, _o, s, ω, _β), _t) => s - σ * r * ω) := by
  ode_deriv [angularResponse, stopDist, orientationODE, timeODE]

theorem angular_response (M b ε γ r σ : ℝ) (v : Vec2) (hb : 0 < b)
    (hr : r ≠ 0) (hM : M = -b ∨ 0 ≤ M) (hσ : σ = 1 ∨ σ = -1) :
    (fun st => curveError r st = 0 ∧ 0 < angularResponse M b ε γ r σ st)
    [[evolve (orientationODE M r v, timeODE) (orientationDomain ε)]]
    (fun ((_p, _d, _o, s, _ω, β), _t) => σ * r * β + stopDist b s < γ * |r|) := by
  apply dC (cut := fun st => curveError r st = 0)
  · exact fun st h => orientation_curve M r ε v hr st h.1
  · intro st h res hrun
    have hend := dIgt (ode := (orientationODE M r v, timeODE))
      (domain := fun st => orientationDomain ε st ∧ curveError r st = 0)
      (pre := fun st => 0 < angularResponse M b ε γ r σ st)
      (angularResponse M b ε γ r σ)
      (fun ((_p, _d, _o, s, ω, _β), _t) => s - σ * r * ω)
      (angularResponse_hasPrime M b ε γ r σ v _)
      (fun _ h => h) ?_ st h.2 res hrun
    · rcases res with ⟨⟨p, d, o, s, ω, β⟩, t⟩
      have hdom := dW (ode := (orientationODE M r v, timeODE))
        (domain := fun st => orientationDomain ε st ∧ curveError r st = 0)
        (pre := fun _ => True) (fun _ h => h) st trivial ((p, d, o, s, ω, β), t) hrun
      have hreserve : 0 ≤ (M / b + 1) * (M / 2 * (ε - t) ^ 2 + (ε - t) * s) :=
        hM.elim (fun heq => by simp [heq, hb.ne'])
          (fun hM => mul_nonneg (add_nonneg (div_nonneg hM hb.le) (by norm_num))
            (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
              (mul_nonneg (sub_nonneg.mpr hdom.1.1) hdom.1.2)))
      dsimp [angularResponse] at hend ⊢
      linarith
    · rintro ⟨⟨p, d, o, s, ω, β⟩, t⟩ ⟨hdom, hcurve⟩
      dsimp [curveError] at hcurve
      rcases hσ with rfl | rfl <;> dsimp <;> nlinarith [hdom.2]

@[reducible]
def TurnSafe (b γ r s β : ℝ) : Prop :=
  ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → σ * r * β + stopDist b s < γ * |r|

@[reducible]
def OrientationInv (b V γ : ℝ) (p d o : Vec2) (s r β : ℝ) (visible : Bool) : Prop :=
  0 ≤ s ∧ UnitDirectionSq d ∧ r ≠ 0 ∧
    (0 < s → stopDist b s + V * s / b < infNorm (p - o) ∨
      (visible = false ∧ TurnSafe b γ r s β))

@[reducible]
def OrientationReady (A b V ε γ : ℝ) (p d o : Vec2) (s a r β : ℝ) (visible : Bool) : Prop :=
  (a = -b ∧ OrientationInv b V γ p d o s r β visible) ∨
  (s = 0 ∧ a = 0 ∧ UnitDirectionSq d ∧ r ≠ 0) ∨
  (a = A ∧ 0 ≤ s ∧ UnitDirectionSq d ∧ r ≠ 0 ∧ β = 0 ∧
    (visible = true → ClearanceGuard A b V ε p o s) ∧ stoppingMargin A b 0 ε s < γ * |r|)

theorem orientation_step (A b V ε γ a r : ℝ) (visible : Bool)
    (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (v p d o : Vec2) (s ω β : ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2)
    (hcurve : 0 < a ∨ 0 < s → ω * r = s) (hready : OrientationReady A b V ε γ p d o s a r β visible) :
    ∀ res ∈ SetM.run (evolve (orientationODE a r v, timeODE) (orientationDomain ε)
      ((p, d, o, s, ω, β), 0)),
      let ((pr, dr, or_, sr, ωr, βr), _t) := res
      OrientationInv b V γ pr dr or_ sr r βr visible ∧ (0 < sr → ωr * r = sr) := by
  rintro ⟨⟨pr, dr, or_, sr, ωr, βr⟩, t⟩ hrun
  have hproj := orientation_projection a r ε v p d o s ω β 0
    ((pr, dr, or_, sr, ωr, βr), t) hrun
  have hdom := dW (ode := (motionODE a r v, timeODE)) (domain := domain ε)
    (pre := fun _ => True) (fun _ h => h)
    ((p, d, s, ω, o), 0) trivial ((pr, dr, sr, ωr, or_), t) hproj
  have hr : r ≠ 0 := by
    rcases hready with h | h | h
    · exact h.2.2.2.1
    · exact h.2.2.2
    · exact h.2.2.2.1
  by_cases hmove : 0 < a ∨ 0 < s
  · have hcurve' : curveError r ((p, d, o, s, ω, β), 0) = 0 := by
      dsimp [curveError]
      nlinarith [hcurve hmove]
    have hcurveEnd := orientation_curve a r ε v hr
      ((p, d, o, s, ω, β), 0) hcurve' ((pr, dr, or_, sr, ωr, βr), t) hrun
    refine ⟨?_, fun _ => ?_⟩
    swap
    · dsimp [curveError] at hcurveEnd
      nlinarith
    rcases hready with ⟨rfl, hs, hd, hr, hinv⟩ | ⟨rfl, rfl, hd, hr⟩ |
      ⟨rfl, hs, hd, hr, rfl, hvis, hturn⟩
    · have hdr := motion_unit_preserved (-b) r ε v
        ((p, d, s, ω, o), 0) hd ((pr, dr, sr, ωr, or_), t) hproj
      apply And.intro hdom.2 (And.intro hdr (And.intro hr ?_))
      intro hpos
      have hstartpos : 0 < s := by
        have hspeed := speed_upper (-b) r ε s v (by linarith)
          ((p, d, s, ω, o), 0) le_rfl ((pr, dr, sr, ωr, or_), t) hproj
        linarith
      rcases hinv hstartpos with hclear | ⟨hvis, hturn⟩
      · exact Or.inl ((passive_response_clearance (-b) b V ε (-b) r hb hV (.inl rfl)
          le_rfl v p d o s ω hv hd
          (by simpa [ClearanceGuard, stoppingMargin, hb.ne'] using hclear)
          ((pr, dr, sr, ωr, or_), t) hproj).2.2 hpos)
      · have hturnres : TurnSafe b γ r sr βr := by
          intro σ hσ
          have hpositive : 0 < angularResponse (-b) b ε γ r σ ((p, d, o, s, ω, β), 0) := by
            dsimp [angularResponse]
            simp only [neg_div, div_self hb.ne', neg_add_cancel, zero_mul, sub_zero]
            linarith [hturn σ hσ]
          exact angular_response (-b) b ε γ r σ v hb hr (.inl rfl) hσ
            ((p, d, o, s, ω, β), 0) ⟨hcurve', hpositive⟩ ((pr, dr, or_, sr, ωr, βr), t) hrun
        exact Or.inr ⟨hvis, hturnres⟩
    · have hzero := speed_upper 0 r ε 0 v le_rfl
        ((p, d, 0, ω, o), 0) le_rfl ((pr, dr, sr, ωr, or_), t) hproj
      have hdr := motion_unit_preserved 0 r ε v
        ((p, d, 0, ω, o), 0) hd ((pr, dr, sr, ωr, or_), t) hproj
      exact ⟨hdom.2, hdr, hr, fun hpos => False.elim (not_lt_of_ge hzero hpos)⟩
    · have hdr := motion_unit_preserved a r ε v
        ((p, d, s, ω, o), 0) hd ((pr, dr, sr, ωr, or_), t) hproj
      apply And.intro hdom.2 (And.intro hdr (And.intro hr ?_))
      intro hpos
      by_cases hvisible : visible = true
      · exact Or.inl ((passive_response_clearance a b V ε a r hb hV (.inr hA)
          le_rfl v p d o s ω hv hd (hvis hvisible)
          ((pr, dr, sr, ωr, or_), t) hproj).2.2 hpos)
      · have hturnres : TurnSafe b γ r sr βr := by
          intro σ hσ
          have hpositive : 0 < angularResponse a b ε γ r σ ((p, d, o, s, ω, 0), 0) := by
            dsimp [angularResponse, stoppingMargin] at hturn ⊢
            simp only [mul_zero, sub_zero, zero_mul, zero_div, add_zero] at hturn ⊢
            linarith
          exact angular_response a b ε γ r σ v hb hr (.inr hA) hσ
            ((p, d, o, s, ω, 0), 0) ⟨hcurve', hpositive⟩ ((pr, dr, or_, sr, ωr, βr), t) hrun
        exact Or.inr ⟨Bool.eq_false_of_not_eq_true hvisible, hturnres⟩
  · push Not at hmove
    have hzero := speed_upper a r ε 0 v hmove.1
      ((p, d, s, ω, o), 0) hmove.2 ((pr, dr, sr, ωr, or_), t) hproj
    have hd : UnitDirectionSq d := by
      rcases hready with h | h | h
      · exact h.2.2.1
      · exact h.2.2.1
      · exact h.2.2.1
    have hdr := motion_unit_preserved a r ε v
      ((p, d, s, ω, o), 0) hd ((pr, dr, sr, ωr, or_), t) hproj
    exact ⟨⟨hdom.2, hdr, hr, fun h => (not_lt_of_ge hzero h).elim⟩,
      fun h => (not_lt_of_ge hzero h).elim⟩

theorem orientation_safe (b V γ : ℝ) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o : Vec2) (s r β : ℝ) (visible : Bool) :
    OrientationInv b V γ p d o s r β visible →
      0 < s → 0 < distanceSq p o ∨ (visible = false ∧ |β| < γ) := by
  rintro ⟨hs, hd, hr, hinv⟩ hpos
  rcases hinv hpos with hclear | ⟨hvis, hturn⟩
  · exact Or.inl (passive_separated b V hb hV p d o s ⟨hs, hd, fun _ => hclear⟩ hpos)
  · have hstop : 0 ≤ stopDist b s := div_nonneg (sq_nonneg s) (by positivity)
    have hp := hturn 1 (.inl rfl)
    have hn := hturn (-1) (.inr rfl)
    have hab : |r * β| < γ * |r| := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    rw [abs_mul] at hab
    have hβ : |β| < γ := by
      have hrpos := abs_pos.mpr hr
      nlinarith
    exact Or.inr ⟨hvis, hβ⟩

theorem passiveResponse_offset_preserved (M b V ε a r σ C : ℝ) (v : Vec2) (i : Fin 2)
    (hb : 0 < b) (hV : 0 ≤ V) (hM : M = -b ∨ 0 ≤ M) (ha : a ≤ M)
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2) (hσ : σ = 1 ∨ σ = -1) :
    (fun st => UnitDirectionSq st.1.2.1 ∧ C < passiveResponse M b V ε σ i st)
    [[evolve (motionODE a r v, timeODE) (domain ε)]]
    (fun st => UnitDirectionSq st.1.2.1 ∧ C < passiveResponse M b V ε σ i st) := by
  apply dC (cut := fun st => UnitDirectionSq st.1.2.1)
  · exact fun st h => motion_unit_preserved a r ε v st h.1
  · intro st h res hrun
    have hdom := dW (ode := (motionODE a r v, timeODE))
      (domain := fun st => domain ε st ∧ UnitDirectionSq st.1.2.1)
      (pre := fun _ => True) (fun _ h => h) st trivial res hrun
    apply And.intro hdom.2
    apply sub_pos.mp
    apply dIgt (ode := (motionODE a r v, timeODE))
      (domain := fun st => domain ε st ∧ UnitDirectionSq st.1.2.1)
      (pre := fun st => C < passiveResponse M b V ε σ i st)
      (fun st => passiveResponse M b V ε σ i st - C)
      (fun ((_p, d, s, _ω, _o), t) => s * (σ * d i + 1) + (V - σ * v i) +
        (M - a) / b * (s + V + (M + b) * (ε - t)))
      (fun path I ho hD t ht =>
        (passiveResponse_hasPrime M b V ε a r σ hb.ne' v i
          (fun st => domain ε st ∧ UnitDirectionSq st.1.2.1) path I ho hD t ht).sub_const C)
      (fun _ h => sub_pos.mpr h) ?_ st h.2 res hrun
    intro st h
    have hMb : 0 ≤ M + b := hM.elim (fun h => by simp [h]) (fun h => by linarith)
    exact add_nonneg
      (add_nonneg (mul_nonneg h.1.2 (signed_direction_nonneg σ i st.1.2.1 hσ h.2))
        (velocity_component_bound V σ v i hV hv hσ))
      (mul_nonneg (div_nonneg (sub_nonneg.mpr ha) hb.le)
        (add_nonneg (add_nonneg h.1.2 hV) (mul_nonneg hMb (sub_nonneg.mpr h.1.1))))

@[reducible]
def FriendlyInv (b V C : ℝ) (p d o : Vec2) (s : ℝ) : Prop :=
  0 ≤ s ∧ UnitDirectionSq d ∧
    (0 < s → stopDist b s + V * s / b + C < infNorm (p - o))

theorem friendly_clearance (M b V ε a r C : ℝ) (hb : 0 < b) (hV : 0 ≤ V)
    (hM : M = -b ∨ 0 ≤ M) (ha : a ≤ M) (v p d o : Vec2) (s ω : ℝ)
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2) (hd : UnitDirectionSq d)
    (hsafe : stoppingMargin M b V ε s + C < infNorm (p - o)) :
    ∀ res ∈ SetM.run (evolve (motionODE a r v, timeODE) (domain ε) ((p, d, s, ω, o), 0)),
      let ((pr, dr, sr, _ω, or_), _t) := res
      FriendlyInv b V C pr dr or_ sr := by
  obtain ⟨i, σ, hσ, hmargin⟩ := signed_witness (stoppingMargin M b V ε s + C) (p - o) hsafe
  have hstart : C < passiveResponse M b V ε σ i ((p, d, s, ω, o), 0) := by
    dsimp [passiveResponse, stoppingMargin] at hmargin ⊢
    simp only [sub_zero] at hmargin ⊢
    linarith
  rintro ⟨⟨pr, dr, sr, ωr, or_⟩, t⟩ hrun
  have h := passiveResponse_offset_preserved M b V ε a r σ C v i hb hV hM ha hv hσ
    ((p, d, s, ω, o), 0) ⟨hd, hstart⟩ ((pr, dr, sr, ωr, or_), t) hrun
  have hdom := dW (ode := (motionODE a r v, timeODE)) (domain := domain ε)
    (pre := fun _ => True) (fun _ h => h)
    ((p, d, s, ω, o), 0) trivial ((pr, dr, sr, ωr, or_), t) hrun
  have hreserve : 0 ≤ (M / b + 1) * (M / 2 * (ε - t) ^ 2 + (ε - t) * (sr + V)) :=
    hM.elim (fun heq => by simp [heq, hb.ne'])
      (fun hM => mul_nonneg (add_nonneg (div_nonneg hM hb.le) (by norm_num))
        (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
          (mul_nonneg (sub_nonneg.mpr hdom.1) (add_nonneg hdom.2 hV))))
  have hle := signed_le_infNorm (pr - or_) i σ hσ
  exact ⟨hdom.2, h.1, fun _ => by dsimp [passiveResponse] at h; dsimp at hle; linarith [h.2]⟩

theorem stopped_friendly (b V C ε a r : ℝ) (v : Vec2) (ha : a ≤ 0) :
    (fun ((_p, d, s, _ω, _o), _t) => s = 0 ∧ UnitDirectionSq d)
    [[evolve (motionODE a r v, timeODE) (domain ε)]]
    (fun ((p, d, s, _ω, o), _t) => FriendlyInv b V C p d o s) := by
  intro st h res hrun
  have hspeed := speed_upper a r ε 0 v ha st h.1.le res hrun
  have hdom := dW (ode := (motionODE a r v, timeODE)) (domain := domain ε)
    (pre := fun _ => True) (fun _ h => h) st trivial res hrun
  exact ⟨hdom.2, motion_unit_preserved a r ε v st h.2 res hrun,
    fun hpos => False.elim (not_lt_of_ge hspeed hpos)⟩

noncomputable def lineSpeedError (a s₀ : ℝ) : (ℝ × ℝ) × ℝ → ℝ :=
  fun ((_p, s), t) => s - s₀ - a * t

noncomputable def linePositionError (a p₀ s₀ : ℝ) : (ℝ × ℝ) × ℝ → ℝ :=
  fun ((p, _s), t) => p - p₀ - s₀ * t - a / 2 * t ^ 2

theorem line_exact (a ε p₀ s₀ : ℝ) :
    ∀ res ∈ SetM.run (evolve (lineMotion a, timeODE) (lineDomain ε) ((p₀, s₀), 0)),
      let ((p, s), t) := res
      0 ≤ t ∧ t ≤ ε ∧ 0 ≤ s ∧ s = s₀ + a * t ∧ p = p₀ + s₀ * t + a / 2 * t ^ 2 := by
  have hsprime : HasPrime (Evolvable.denotation (lineMotion a, timeODE)) (lineDomain ε)
      (lineSpeedError a s₀) (fun _ => 0) := by
    ode_deriv [lineSpeedError, lineMotion, timeODE]
  have hspeed := dIeq (ode := (lineMotion a, timeODE)) (domain := lineDomain ε)
    (pre := fun st => lineSpeedError a s₀ st = 0)
    (lineSpeedError a s₀) (fun _ => 0) hsprime (fun _ h => h) (fun _ _ => rfl)
  have hposition :
      (fun st => lineSpeedError a s₀ st = 0 ∧ linePositionError a p₀ s₀ st = 0)
      [[evolve (lineMotion a, timeODE) (lineDomain ε)]]
      (fun st => linePositionError a p₀ s₀ st = 0) := by
    apply dC (cut := fun st => lineSpeedError a s₀ st = 0)
    · exact fun st h => hspeed st h.1
    · apply dIeq (linePositionError a p₀ s₀) (lineSpeedError a s₀)
      · ode_deriv [linePositionError, lineSpeedError, lineMotion, timeODE]
        grind
      · exact fun _ h => h.2
      · exact fun _ h => h.2
  have htprime : HasPrime (Evolvable.denotation (lineMotion a, timeODE)) (lineDomain ε)
      (fun st => st.2) (fun _ => 1) := by ode_deriv [lineMotion, timeODE]
  rintro ⟨⟨p, s⟩, t⟩ hrun
  have hs := hspeed ((p₀, s₀), 0) (by simp [lineSpeedError]) ((p, s), t) hrun
  have hp := hposition ((p₀, s₀), 0) (by simp [lineSpeedError, linePositionError]) ((p, s), t) hrun
  have ht := dIge (ode := (lineMotion a, timeODE)) (domain := lineDomain ε)
    (pre := fun st => 0 ≤ st.2) (fun st => st.2) (fun _ => 1) htprime
    (fun _ h => h) (fun _ _ => by norm_num) ((p₀, s₀), 0) le_rfl ((p, s), t) hrun
  have hdom := dW (ode := (lineMotion a, timeODE)) (domain := lineDomain ε)
    (pre := fun _ => True) (fun _ h => h) ((p₀, s₀), 0) trivial ((p, s), t) hrun
  exact ⟨ht, hdom.1, hdom.2, by dsimp [lineSpeedError] at hs; linarith,
    by dsimp [linePositionError] at hp; linarith⟩

@[reducible]
def WaypointInv (b g Δg Vg p s : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ Vg ∧ p + stopDist b s < g + Δg

@[reducible]
def WaypointReady (A b ε g Δg Vg p s a : ℝ) : Prop :=
  (a = -b ∧ WaypointInv b g Δg Vg p s) ∨
  (s = 0 ∧ a = 0 ∧ WaypointInv b g Δg Vg p s) ∨
  (a = A ∧ 0 ≤ s ∧ p + stoppingMargin A b 0 ε s < g + Δg ∧ s + A * ε ≤ Vg) ∨
  (p ≤ g - Δg ∧ 0 ≤ s ∧ s ≤ Vg ∧ a ≤ (Vg - s) / ε)

theorem waypoint_phase (A b ε g Δg Vg p s a : ℝ)
    (hbounds : WaypointBounds A b ε Δg Vg)
    (hready : WaypointReady A b ε g Δg Vg p s a) :
    ∀ res ∈ SetM.run (evolve (lineMotion a, timeODE) (lineDomain ε) ((p, s), 0)),
      WaypointInv b g Δg Vg res.1.1 res.1.2 := by
  rcases hbounds with ⟨hA, hb, hε, hVg, hΔg⟩
  have hV : 0 ≤ Vg := by nlinarith
  have hstopV : 0 ≤ stopDist b Vg := div_nonneg (sq_nonneg _) (by positivity)
  have hΔ : 0 < Δg := by nlinarith
  rintro ⟨⟨pr, sr⟩, t⟩ hrun
  obtain ⟨ht, htε, hsr, hs, hp⟩ := line_exact a ε p s ((pr, sr), t) hrun
  rcases hready with ⟨rfl, hs₀, hsV, hclear⟩ | ⟨rfl, rfl, hs₀, hsV, hclear⟩ |
    ⟨rfl, hs₀, hclear, hsV⟩ | ⟨hpg, hs₀, hsV, haV⟩
  · have hbarrier : pr + stopDist b sr = p + stopDist b s := by
      rw [hp, hs]
      unfold stopDist
      field_simp
      ring
    exact ⟨hsr, by nlinarith, by linarith⟩
  · simp only [zero_mul, add_zero] at hs hp
    simpa [WaypointInv, hs, hp] using And.intro hsr (And.intro hsV hclear)
  · have hreserve : 0 ≤ (a / b + 1) * (a / 2 * (ε - t) ^ 2 + (ε - t) * sr) :=
      mul_nonneg (add_nonneg (div_nonneg hA.le hb.le) (by norm_num))
        (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
          (mul_nonneg (sub_nonneg.mpr htε) hsr))
    have hbarrier : pr + stopDist b sr +
        (a / b + 1) * (a / 2 * (ε - t) ^ 2 + (ε - t) * sr) =
        p + stoppingMargin a b 0 ε s := by
      rw [hp, hs]
      unfold stoppingMargin stopDist
      field_simp
      ring
    exact ⟨hsr, by nlinarith, by linarith⟩
  · have hterminal : s + a * ε ≤ Vg := by
      have h := (le_div_iff₀ hε).mp haV
      linarith
    have hsrV : sr ≤ Vg := by
      by_cases ha : 0 ≤ a
      · nlinarith
      · nlinarith
    have hpr : pr ≤ p + Vg * ε := by
      nlinarith [mul_nonneg ht (sub_nonneg.mpr hsV),
        mul_nonneg ht (sub_nonneg.mpr hsrV), mul_nonneg hV (sub_nonneg.mpr htε)]
    have hstop : stopDist b sr ≤ stopDist b Vg := by unfold stopDist; gcongr
    exact ⟨hsr, hsrV, by linarith⟩

theorem line_evolution (a ε p s T : ℝ) (hs : 0 ≤ s) (hT : 0 ≤ T) (hTε : T ≤ ε)
    (hsT : 0 ≤ s + a * T) :
    ((p + s * T + a / 2 * T ^ 2, s + a * T), T) ∈
      SetM.run (evolve (lineMotion a, timeODE) (lineDomain ε) ((p, s), 0)) := by
  apply SemanticODE.mem_evolveSemantic _ (lineDomain ε) ((p, s), 0) T
    (fun t => ((p + s * t + a / 2 * t ^ 2, s + a * t), t)) hT
  constructor
  · simp
  · constructor
    · intro t ht
      apply And.intro (ht.2.trans hTε)
      by_cases ha : 0 ≤ a
      · nlinarith [mul_nonneg ha ht.1]
      · nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge ha)) (sub_nonneg.mpr ht.2)]
    · constructor
      · intro t ht
        have hp : HasDerivAt (fun τ : ℝ => p + s * τ + a / 2 * τ ^ 2) (s + a * t) t := by
          convert ((hasDerivAt_const t p).add ((hasDerivAt_id t).const_mul s)).add
            (((hasDerivAt_id t).pow 2).const_mul (a / 2)) using 1
          · rfl
          · dsimp
            ring
        have hs := (hasDerivAt_const t s).add ((hasDerivAt_id t).const_mul a)
        simpa [lineMotion] using (hp.prodMk hs).hasDerivWithinAt (s := Set.Icc 0 T)
      · intro t ht
        exact (hasDerivAt_id t).hasDerivWithinAt

def intersectionProjection (robot : Bool) : (ℝ × ℝ × ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
  fun ((p, s, o, v), t) => if robot then ((p, s), t) else ((o, v), t)

theorem intersection_projection (robot : Bool) (a ao ε Vmin p s o v : ℝ) (hVmin : 0 ≤ Vmin) :
    ∀ res ∈ SetM.run (evolve (intersectionMotion a ao, timeODE) (intersectionDomain ε Vmin)
      ((p, s, o, v), 0)),
      intersectionProjection robot res ∈ SetM.run
        (evolve (lineMotion (if robot then a else ao), timeODE) (lineDomain ε)
          (intersectionProjection robot ((p, s, o, v), 0))) := by
  exact (evolveSemantic_spec (Evolvable.denotation (intersectionMotion a ao, timeODE))
    (intersectionDomain ε Vmin) ((p, s, o, v), 0)).le_wp (by
    intro T hT path hevol
    apply SemanticODE.mem_evolveSemantic _ (lineDomain ε)
      (intersectionProjection robot ((p, s, o, v), 0)) T
      (fun t => intersectionProjection robot (path t)) hT
    constructor
    · exact congrArg (intersectionProjection robot) hevol.1
    · constructor
      · intro t ht
        have h := hevol.2.1 t ht
        cases robot
        · exact ⟨h.1, hVmin.trans h.2.2⟩
        · exact ⟨h.1, h.2.1⟩
      · constructor
        · intro t ht
          have h := hevol.2.2.1 t ht
          cases robot
          · exact h.snd.snd.fst.prodMk h.snd.snd.snd
          · exact h.fst.prodMk h.snd.fst
        · cases robot <;> exact hevol.2.2.2)

@[reducible]
def Early (A p s o v : ℝ) : Prop := o + v * (-p / s) + A / 2 * (-p / s) ^ 2 < 0

@[reducible]
def Late (Vmin p s o : ℝ) : Prop := 0 < o + Vmin * (-p) / s

@[reducible]
def IntersectionInv (A b Vmin p s o v : ℝ) : Prop :=
  0 ≤ s ∧ Vmin ≤ v ∧
    (AfterX p o ∨ p + stopDist b s < 0 ∨ (0 < s ∧ (Early A p s o v ∨ Late Vmin p s o)))

theorem crossing_early (A p s o v a ao t pr sr or_ vr : ℝ)
    (hA : 0 ≤ A) (hs : 0 < s) (hv : 0 ≤ v) (ha : 0 ≤ a) (hao : ao ≤ A)
    (ht : 0 ≤ t) (hpr : pr ≤ 0)
    (hp : pr = p + s * t + a / 2 * t ^ 2) (hsp : sr = s + a * t)
    (ho : or_ = o + v * t + ao / 2 * t ^ 2) (hvr : vr = v + ao * t)
    (hearly : Early A p s o v) : Early A pr sr or_ vr := by
  have hsr : 0 < sr := by nlinarith [mul_nonneg ha ht]
  let T₀ := -p / s
  let T₁ := -pr / sr
  have hT₀eq : T₀ * s = -p := by dsimp [T₀]; field_simp
  have hT₁eq : T₁ * sr = -pr := by dsimp [T₁]; field_simp
  have hT₁ : 0 ≤ T₁ := div_nonneg (neg_nonneg.mpr hpr) hsr.le
  have htT₀ : t ≤ T₀ := by nlinarith [mul_nonneg ha (sq_nonneg t)]
  have hsum : t + T₁ ≤ T₀ := by
    have hprod := mul_nonneg (mul_nonneg ha ht) (show 0 ≤ T₀ - t / 2 by linarith)
    nlinarith
  have hT₀ : 0 ≤ T₀ := ht.trans htT₀
  have hfirst : or_ + vr * T₁ + A / 2 * T₁ ^ 2 ≤
      o + v * (t + T₁) + A / 2 * (t + T₁) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hao) (sq_nonneg t),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hao) ht) hT₁]
  have hsecond : o + v * (t + T₁) + A / 2 * (t + T₁) ^ 2 ≤
      o + v * T₀ + A / 2 * T₀ ^ 2 := by
    nlinarith [mul_nonneg hv (sub_nonneg.mpr hsum),
      mul_nonneg hA (mul_nonneg (sub_nonneg.mpr hsum) (by linarith : 0 ≤ T₀ + (t + T₁)))]
  exact hfirst.trans_lt (hsecond.trans_lt hearly)

theorem crossing_late (Vmin Smax p s o v a ao t pr sr or_ vr : ℝ)
    (hV : 0 < Vmin) (hS : 0 < Smax) (hs : 0 < s) (hv : Vmin ≤ v) (hvrV : Vmin ≤ vr)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hpr : pr ≤ 0) (hsrS : sr ≤ Smax)
    (hp : pr = p + s * t + a / 2 * t ^ 2) (hsp : sr = s + a * t)
    (ho : or_ = o + v * t + ao / 2 * t ^ 2) (hvr : vr = v + ao * t)
    (hlate : 0 < o + Vmin * (-p) / Smax) : Late Vmin pr sr or_ := by
  have hsr : 0 < sr := by nlinarith [mul_nonneg ha ht]
  let T₀ := -p / Smax
  let T₁ := -pr / sr
  have hT₀eq : T₀ * Smax = -p := by dsimp [T₀]; field_simp
  have hT₁eq : T₁ * sr = -pr := by dsimp [T₁]; field_simp
  have hT₁ : 0 ≤ T₁ := div_nonneg (neg_nonneg.mpr hpr) hsr.le
  have hsum : T₀ ≤ t + T₁ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsrS) ht,
      mul_nonneg (sub_nonneg.mpr hsrS) hT₁, mul_nonneg ha (sq_nonneg t)]
  have hoLower : o + Vmin * t ≤ or_ := by
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hv), mul_nonneg ht (sub_nonneg.mpr hvrV)]
  change 0 < or_ + Vmin * (-pr) / sr
  rw [mul_div_assoc]
  have hlate' : 0 < o + Vmin * T₀ := by
    dsimp [T₀]
    convert hlate using 1
    ring
  change 0 < or_ + Vmin * T₁
  nlinarith

theorem intersection_fallback (A b Vmin ε p s o v : ℝ)
    (hinv : IntersectionInv A b Vmin p s o v)
    (hafter : ¬AfterX p o) (hfast : ¬PassFaster A Vmin ε p s o v)
    (hcoast : ¬PassCoast Vmin p s o) : p + stopDist b s < 0 := by
  rcases hinv.2.2 with h | h | ⟨hs, h | h⟩
  · exact False.elim (hafter h)
  · exact h
  · exact False.elim (hfast ⟨hs, Or.inl h⟩)
  · exact False.elim (hcoast ⟨hs, h⟩)

@[reducible]
def IntersectionReady (A b Vmin ε p s o v a : ℝ) : Prop :=
  AfterX p o ∨
  (PassFaster A Vmin ε p s o v ∧ 0 ≤ a ∧ a ≤ A) ∨
  (PassCoast Vmin p s o ∧ a = 0) ∨
  (a = -b ∧ p + stopDist b s < 0) ∨
  (a = 0 ∧ s = 0 ∧ p < 0) ∨
  (a = A ∧ p + stoppingMargin A b 0 ε s < 0)

theorem intersection_phase (A b Vmin ε p s o v a ao : ℝ)
    (hA : 0 < A) (hb : 0 < b) (hV : 0 < Vmin) (hε : 0 < ε)
    (hs₀ : 0 ≤ s) (hv₀ : Vmin ≤ v) (hao : ao ≤ A)
    (hready : IntersectionReady A b Vmin ε p s o v a) :
    ∀ res ∈ SetM.run (evolve (intersectionMotion a ao, timeODE) (intersectionDomain ε Vmin)
      ((p, s, o, v), 0)),
      IntersectionInv A b Vmin res.1.1 res.1.2.1 res.1.2.2.1 res.1.2.2.2 := by
  rintro ⟨⟨pr, sr, or_, vr⟩, t⟩ hrun
  have hr := intersection_projection true a ao ε Vmin p s o v hV.le
    ((pr, sr, or_, vr), t) hrun
  have ho := intersection_projection false a ao ε Vmin p s o v hV.le
    ((pr, sr, or_, vr), t) hrun
  obtain ⟨ht, htε, hsr, hsp, hp⟩ := line_exact a ε p s ((pr, sr), t) hr
  obtain ⟨_, _, _, hvr, hop⟩ := line_exact ao ε o v ((or_, vr), t) ho
  have hdom := dW (ode := (intersectionMotion a ao, timeODE)) (domain := intersectionDomain ε Vmin)
    (pre := fun _ => True) (fun _ h => h) ((p, s, o, v), 0) trivial ((pr, sr, or_, vr), t) hrun
  have hvrV : Vmin ≤ vr := hdom.2.2
  have hpp : p ≤ pr := by nlinarith [mul_nonneg ht hs₀, mul_nonneg ht hsr]
  have hoo : o ≤ or_ := by
    nlinarith [mul_nonneg ht (hV.le.trans hv₀), mul_nonneg ht (hV.le.trans hvrV)]
  apply And.intro hsr (And.intro hvrV ?_)
  by_cases hafter : AfterX pr or_
  · exact Or.inl hafter
  · have hpr : pr ≤ 0 := le_of_not_gt (fun h => hafter (Or.inl h))
    have hor : or_ ≤ 0 := le_of_not_gt (fun h => hafter (Or.inr h))
    rcases hready with h | ⟨⟨hspos, hearly | hlate⟩, ha, haA⟩ |
      ⟨⟨hspos, hlate⟩, rfl⟩ | ⟨rfl, hstop⟩ | ⟨rfl, rfl, hpneg⟩ | ⟨rfl, hmargin⟩
    · rcases h with h | h <;> linarith
    · exact Or.inr (Or.inr ⟨by nlinarith [mul_nonneg ha ht],
        Or.inl (crossing_early A p s o v a ao t pr sr or_ vr hA.le hspos (hV.le.trans hv₀)
          ha hao ht hpr hp hsp hop hvr hearly)⟩)
    · have hsrS : sr ≤ s + A * ε := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr htε), mul_nonneg (sub_nonneg.mpr haA) hε.le]
      exact Or.inr (Or.inr ⟨by nlinarith [mul_nonneg ha ht],
        Or.inr (crossing_late Vmin (s + A * ε) p s o v a ao t pr sr or_ vr hV
          (by nlinarith) hspos hv₀ hvrV ha ht hpr hsrS hp hsp hop hvr hlate)⟩)
    · have hsrS : sr ≤ s := by simpa using hsp.le
      exact Or.inr (Or.inr ⟨by simpa [hsp] using hspos,
        Or.inr (crossing_late Vmin s p s o v 0 ao t pr sr or_ vr hV hspos hspos hv₀ hvrV
          le_rfl ht hpr hsrS hp hsp hop hvr hlate)⟩)
    · have hbarrier : pr + stopDist b sr = p + stopDist b s := by
        rw [hp, hsp]
        unfold stopDist
        field_simp
        ring
      exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inl (by simpa [stopDist, hp, hsp] using hpneg))
    · have hreserve : 0 ≤ (a / b + 1) * (a / 2 * (ε - t) ^ 2 + (ε - t) * sr) :=
        mul_nonneg (add_nonneg (div_nonneg hA.le hb.le) (by norm_num))
          (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
            (mul_nonneg (sub_nonneg.mpr htε) hsr))
      have hbarrier : pr + stopDist b sr +
          (a / b + 1) * (a / 2 * (ε - t) ^ 2 + (ε - t) * sr) =
          p + stoppingMargin a b 0 ε s := by
        rw [hp, hsp]
        unfold stoppingMargin stopDist
        field_simp
        ring
      exact Or.inr (Or.inl (by linarith))

theorem intersection_safe (A b Vmin p s o v : ℝ) (hb : 0 < b)
    (hinv : IntersectionInv A b Vmin p s o v) : p = 0 → o ≠ 0 := by
  intro hp ho
  have h : stopDist b s < 0 := by
    simpa [hp, ho, AfterX, Early, Late] using hinv.2.2
  exact not_lt_of_ge (div_nonneg (sq_nonneg s) (show 0 ≤ 2 * b by positivity)) h

theorem intersection_evolution (a ε Vmin p s o v T : ℝ) (hs : 0 ≤ s)
    (hv : Vmin ≤ v) (hT : 0 ≤ T) (hTε : T ≤ ε) (hsT : 0 ≤ s + a * T) :
    ((p + s * T + a / 2 * T ^ 2, s + a * T, o + v * T, v), T) ∈
      SetM.run (evolve (intersectionMotion a 0, timeODE) (intersectionDomain ε Vmin)
        ((p, s, o, v), 0)) := by
  apply SemanticODE.mem_evolveSemantic _ (intersectionDomain ε Vmin) ((p, s, o, v), 0) T
    (fun t => ((p + s * t + a / 2 * t ^ 2, s + a * t, o + v * t, v), t)) hT
  constructor
  · simp
  · constructor
    · intro t ht
      apply And.intro (ht.2.trans hTε)
      apply And.intro ?_ hv
      by_cases ha : 0 ≤ a
      · nlinarith [mul_nonneg ha ht.1]
      · nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge ha)) (sub_nonneg.mpr ht.2)]
    · constructor
      · intro t ht
        have hp : HasDerivAt (fun τ : ℝ => p + s * τ + a / 2 * τ ^ 2) (s + a * t) t := by
          convert ((hasDerivAt_const t p).add ((hasDerivAt_id t).const_mul s)).add
            (((hasDerivAt_id t).pow 2).const_mul (a / 2)) using 1
          · rfl
          · dsimp
            ring
        have hs := (hasDerivAt_const t s).add ((hasDerivAt_id t).const_mul a)
        have ho := (hasDerivAt_const t o).add ((hasDerivAt_id t).const_mul v)
        simpa [intersectionMotion] using
          (hp.prodMk (hs.prodMk (ho.prodMk (hasDerivAt_const t v)))).hasDerivWithinAt
            (s := Set.Icc 0 T)
      · intro t ht
        exact (hasDerivAt_id t).hasDerivWithinAt

end IJRR17
