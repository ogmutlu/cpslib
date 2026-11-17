import CPSLib.Examples.IJRR17.Proof
import CPSLib.Examples.IJRR17.Extra.Model

/-!
# Independent Proofs of the IJRR17 Corollaries and Corrected Theorem 10

The corrected Theorem 10 requires explicit initial obstacle-velocity bounds.
The counterexample to the printed claim is in `Counterexample.lean`.
No challenge module is imported.
-/

open CPSLib Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true

namespace IJRR17

/-- Archive "Corollary 1.2: Static safety with margin for imperfect trajectories":
the squared direction length is within `Δd` of one. -/
@[reducible]
def ApproxDirection (Δd : ℝ) (d : Vec2) : Prop :=
  1 - Δd ≤ d 0 ^ 2 + d 1 ^ 2 ∧ d 0 ^ 2 + d 1 ^ 2 ≤ 1 + Δd

@[reducible]
def ImperfectInitial (Δd : ℝ) (p d o : Vec2) (s : ℝ) : Prop :=
  s = 0 ∧ 0 < distanceSq p o ∧ ApproxDirection Δd d

/-! ## Archive Corollaries 1.2 and 1.3: static safety with imperfect trajectories -/

theorem approximate_direction_component (Δd σ : ℝ) (i : Fin 2) (d : Vec2)
    (hΔ : 0 ≤ Δd) (hσ : σ = 1 ∨ σ = -1) (hd : ApproxDirection Δd d) :
    0 ≤ σ * d i + (1 + Δd) := by
  fin_cases i <;> rcases hσ with rfl | rfl <;>
    dsimp [ApproxDirection] at hd ⊢ <;>
    nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (1 + Δd + d 0),
      sq_nonneg (1 + Δd - d 0), sq_nonneg (1 + Δd + d 1),
      sq_nonneg (1 + Δd - d 1)]

theorem approximate_direction_preserved (Δd a r ε : ℝ) :
    (fun st => ApproxDirection Δd st.1.2.1)
    [[evolve (motionODE a r timeODEime) (domain ε)]]
    (fun st => ApproxDirection Δd st.1.2.1) := by
  intro initial hpre final hrun
  have hp : HasPrime (Evolvable.denotation (motionODE a r timeODEime)) (domain ε)
      (fun st => directionEnergy st - directionEnergy initial) (fun _ => 0) := by
    ode_deriv [directionEnergy, motionODtimeODEime, perp]
  have heq := dIeq (ode := (motionODE a r timeODEime)) (domain := domain ε)
    (pre := fun st => directionEnergy st - directionEnergy initial = 0)
    (fun st => directionEnergy st - directionEnergy initial) (fun _ => 0) hp
    (fun _ h => h) (fun _ _ => rfl) initial (sub_self _) final hrun
  dsimp [directionEnergy, ApproxDirection] at hpre heq ⊢
  constructor <;> linarith

noncomputable def imperfectResponse (A b ε Δd σ : ℝ) (i : Fin 2) :
    (Vec2 × Vec2 × Vec2 × ℝ × ℝ) × ℝ → ℝ :=
  fun ((p, _d, o, s, _ω), t) => σ * (p i - o i) - (1 + Δd) * stopDist b s -
    (1 + Δd) * (A / b + 1) * (A / 2 * (ε - t) ^ 2 + (ε - t) * s)

theorem imperfectResponse_hasPrime (A b ε Δd r σ : ℝ) (i : Fin 2) (D) :
    HasPrime (Evolvable.denotation (motionODE A r timeODEime)) D
      (imperfectResponse A b ε Δd σ i)
      (fun ((_p, d, _o, s, _ω), _t) => s * (σ * d i + (1 + Δd))) := by
  ode_deriv [imperfectResponse, stopDist, motionODtimeODEime]

theorem imperfect_response_signed (b ε Δd a r σ : ℝ) (i : Fin 2) (hb : 0 < b)
    (hΔ : 0 ≤ Δd) (ha : a = -b ∨ 0 ≤ a) (hσ : σ = 1 ∨ σ = -1) :
    (fun ((p, d, o, s, _ω), t) => t = 0 ∧ ApproxDirection Δd d ∧
      (1 + Δd) * stoppingMargin a b 0 ε s < σ * (p i - o i))
    [[evolve (motionODE a r timeODEime) (domain ε)]]
    (fun ((p, d, o, s, _ω), _t) =>
      0 ≤ s ∧ ApproxDirection Δd d ∧ (1 + Δd) * stopDist b s < σ * (p i - o i)) := by
  apply dC (cut := fun st => ApproxDirection Δd st.1.2.1)
  · exact fun st h => approximate_direction_preserved Δd a r ε st h.2.1
  · rintro ⟨⟨p₀, d₀, o₀, s₀, ω₀⟩, t₀⟩ ⟨rfl, hd, hmargin⟩
      ⟨⟨p, d, o, s, ω⟩, t⟩ hrun
    have hstart : 0 < imperfectResponse a b ε Δd σ i ((p₀, d₀, o₀, s₀, ω₀), 0) := by
      dsimp [imperfectResponse, stoppingMargin] at hmargin ⊢
      simp only [zero_mul, zero_div, add_zero, sub_zero] at hmargin ⊢
      nlinarith
    have hend := dIgt (ode := (motionODE a r timeODEime))
      (domain := fun st => domain ε st ∧ ApproxDirection Δd st.1.2.1)
      (pre := fun st => 0 < imperfectResponse a b ε Δd σ i st)
      (imperfectResponse a b ε Δd σ i)
      (fun ((_p, d, _o, s, _ω), _t) => s * (σ * d i + (1 + Δd)))
      (imperfectResponse_hasPrime a b ε Δd r σ i _)
      (fun _ h => h)
      (fun st h => mul_nonneg h.1.2
        (approximate_direction_component Δd σ i st.1.2.1 hΔ hσ h.2))
      ((p₀, d₀, o₀, s₀, ω₀), 0) hstart ((p, d, o, s, ω), t) hrun
    have hdom := dW (ode := (motionODE a r timeODEime))
      (domain := fun st => domain ε st ∧ ApproxDirection Δd st.1.2.1)
      (pre := fun _ => True) (fun _ h => h)
      ((p₀, d₀, o₀, s₀, ω₀), 0) trivial ((p, d, o, s, ω), t) hrun
    have hreserve :
        0 ≤ (a / b + 1) * (a / 2 * (ε - t) ^ 2 + (ε - t) * s) :=
      ha.elim (fun heq => by simp [heq, hb.ne'])
        (fun ha => mul_nonneg (add_nonneg (div_nonneg ha hb.le) (by norm_num))
          (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
            (mul_nonneg (sub_nonneg.mpr hdom.1.1) hdom.1.2)))
    have hscaled := mul_nonneg (show 0 ≤ 1 + Δd by linarith) hreserve
    exact ⟨hdom.1.2, hdom.2, by dsimp [imperfectResponse] at hend; nlinarith⟩

@[reducible] def ImperfectInv (b Δd : ℝ) (p d o : Vec2) (s : ℝ) : Prop :=
  0 ≤ s ∧ ApproxDirection Δd d ∧ (1 + Δd) * stopDist b s < infNorm (p - o)

@[reducible] def ImperfectReady (A b ε Δd : ℝ) (p d o : Vec2) (s a : ℝ) : Prop :=
  (a = -b ∧ ImperfectInv b Δd p d o s) ∨
  (s = 0 ∧ a = 0 ∧ ImperfectInv b Δd p d o s) ∨
  (a = A ∧ 0 ≤ s ∧ ApproxDirection Δd d ∧ ImperfectSafe A b ε Δd p o s)

theorem imperfect_initial (b Δd : ℝ) (p d o : Vec2) (s : ℝ) :
    ImperfectInitial Δd p d o s → ImperfectInv b Δd p d o s := by
  rintro ⟨rfl, hsep, hd⟩
  exact ⟨le_rfl, hd, by simpa [stopDist] using
    (infNorm_pos_iff_distanceSq p o).mpr hsep⟩

theorem imperfect_separated (b Δd : ℝ) (hb : 0 < b) (hΔ : 0 ≤ Δd)
    (p d o : Vec2) (s : ℝ) (h : ImperfectInv b Δd p d o s) :
    0 < distanceSq p o := by
  exact (infNorm_pos_iff_distanceSq p o).mp
    ((mul_nonneg (by linarith) (div_nonneg (sq_nonneg s) (by positivity))).trans_lt h.2.2)

noncomputable def imperfectControl (A b Ω ε Δd : ℝ) (p _d o : Vec2)
    (s sm ω r : ℝ) :=
  ctrl_robot b Ω (pure A) (fun p o s _ => ImperfectSafe A b ε Δd p o s) p o s sm ω r

@[spec] theorem imperfectControl_spec (A b Ω ε Δd : ℝ) (p d o : Vec2) (s sm ω r : ℝ) :
    ⦃sm = s ∧ ImperfectInv b Δd p d o s⦄ imperfectControl A b Ω ε Δd p d o s sm ω r
    ⦃fun (a, _ω, _r, o) => ImperfectReady A b ε Δd p d o s a⦄ := by
  unfold imperfectControl ctrl_robot
  vcgen
  constructor
  · vcgen
    simp_all
  · vcgen
    constructor
    all_goals vcgen
    all_goals simp_all

theorem imperfect_clearance (b ε Δd a r : ℝ) (hb : 0 < b) (hΔ : 0 ≤ Δd)
    (ha : a = -b ∨ 0 ≤ a) (p d o : Vec2) (s ω : ℝ)
    (hd : ApproxDirection Δd d) (hsafe : ImperfectSafe a b ε Δd p o s) :
    ∀ res ∈ SetM.run (evolve (motionODE a r timeODEime) (domain ε) ((p, d, o, s, ω), 0)),
      let ((pr, dr, or_, sr, _ω), _t) := res
      ImperfectInv b Δd pr dr or_ sr := by
  obtain ⟨i, σ, hσ, hmargin⟩ :=
    signed_witness ((1 + Δd) * stoppingMargin a b 0 ε s) (p - o) hsafe
  rintro ⟨⟨pr, dr, or_, sr, ωr⟩, t⟩ hrun
  have h := imperfect_response_signed b ε Δd a r σ i hb hΔ ha hσ
    ((p, d, o, s, ω), 0) ⟨rfl, hd, by simpa using hmargin⟩
    ((pr, dr, or_, sr, ωr), t) hrun
  exact ⟨h.1, h.2.1, h.2.2.trans_le
    (by simpa using signed_le_infNorm (pr - or_) i σ hσ)⟩

noncomputable def imperfectDyn (_A _b ε _Δd a r : ℝ) (v p d o : Vec2) (s ω : ℝ) :=
  dyn ε a r v p d o s ω

@[spec] theorem imperfectDyn_spec (A b ε Δd a r : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (hΔ : 0 ≤ Δd) (v p d o : Vec2) (s ω : ℝ) :
    ⦃v = 0 ∧ ImperfectReady A b ε Δd p d o s a⦄
    imperfectDyn A b ε Δd a r v p d o s ω
    ⦃fun (p, d, o, s, _ω) => ImperfectInv b Δd p d o s⦄ := by
  unfold imperfectDyn dyn
  vcgen (errorOnMissingSpec := false)
  rename_i hpre
  simp only [SetM.wp_pure, binderNameHint]
  rcases hpre with ⟨rfl, hready⟩
  rcases hready with ⟨rfl, hs, hd, hclear⟩ | ⟨rfl, rfl, hs, hd, hclear⟩ |
    ⟨rfl, hs, hd, hsafe⟩
  · exact imperfect_clearance b ε Δd (-b) r hb hΔ (.inl rfl) p d o s ω hd
      (by simpa [ImperfectSafe, stoppingMargin, hb.ne'] using hclear)
  · exact imperfect_clearance b ε Δd 0 r hb hΔ (.inr le_rfl) p d o 0 ω hd
      (by simpa [ImperfectSafe, stoppingMargin, stopDist] using hclear)
  · exact imperfect_clearance b ε Δd a r hb hΔ (.inr hA) p d o s ω hd hsafe

noncomputable def dwss_imperfect' (A b Ω ε Δd : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (hΔ : 0 ≤ Δd) (p d o : Vec2) (s ω r : ℝ) :
    SetM Result
    requires ImperfectInv b Δd p d o s
    ensures res => ImperfectInv b Δd res.positidirectobstacspeedeonn res.d res.o res.s
    := do
  let mut (p, d, o, s, ω, r, v) := (p, d, o, s, ω, r, (0 : Vec2))
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => ImperfectInv b Δd p d o s do
    let (pMeasured, sMeasured) ← pure (p, s)
    v ← pure 0
    let (a, ω_new, r_new, o_new) ← imperfectControl A b Ω ε Δd pMeasured d o s sMeasured ω r
    ω := ω_new
    r := r_new
    o := o_new
    let aActual ← pure a
    (p, d, o, s, ω) ← imperfectDyn A b ε Δd aActual r v p d o s ω
  return { posdirobsspeedaclectiontion, d, o, s, ω, r, v }

theorem dwss_imperfect_eq (A b Ω ε Δd : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (hΔ : 0 ≤ Δd) (p d o : Vec2) (s ω r : ℝ) :
    dwss_imperfect A b Ω ε Δd p d o s ω r =
      dwss_imperfect' A b Ω ε Δd hA hb hΔ p d o s ω r := by rfl

/-- Archive "Corollary 1.2: Static safety with margin for imperfect trajectories". -/
theorem dwss_imperfect_safe :
    ∀ A b Ω ε Δd p d o s ω r,
      Bounds A b 0 ε → (0 ≤ Δd ∧ Δd ≤ 1) → ImperfectInitial Δd p d o s →
        ∀ res ∈ SetM.run (dwss_imperfect A b Ω ε Δd p d o s ω r),
          0 < distanceSq res.positiobstaclen res.o := by
  intro A b Ω ε Δd p d o s ω r hb hΔ hi res hrun
  exact imperfect_separated b Δd hb.2.1 hΔ.1 _ _ _ _
    ((dwss_imperfect'.spec A b Ω ε Δd hb.1 hb.2.1 hΔ.1 p d o s ω r).le_wp
      (imperfect_initial b Δd p d o s hi) res hrun)

theorem imperfectSafeNoDiv_iff (A b ε Δd : ℝ) (p o : Vec2) (s : ℝ) (hb : 0 < b) :
    ImperfectSafeNoDiv A b ε Δd p o s ↔ ImperfectSafe A b ε Δd p o s := by
  have heq : (1 + Δd) * s ^ 2 + (1 + Δd) * (A + b) * (A * ε ^ 2 + 2 * ε * s) =
      2 * b * ((1 + Δd) * stoppingMargin A b 0 ε s) := by
    dsimp [stoppingMargin, stopDist]
    field_simp
    ring
  unfold ImperfectSafeNoDiv ImperfectSafe
  rw [heq, mul_lt_mul_iff_right₀ (show 0 < 2 * b by positivity)]

theorem dwss_imperfect_no_div_eq (A b Ω ε Δd : ℝ) (p d o : Vec2) (s ω r : ℝ)
    (hb : 0 < b) :
    dwss_imperfect_no_div A b Ω ε Δd p d o s ω r =
      dwss_imperfect A b Ω ε Δd p d o s ω r := by
  have hsafe : (fun p o s (_ : ℝ) => ImperfectSafeNoDiv A b ε Δd p o s) =
      (fun p o s (_ : ℝ) => ImperfectSafe A b ε Δd p o s) := by
    funext p o s _
    exact propext (imperfectSafeNoDiv_iff A b ε Δd p o s hb)
  unfold dwss_imperfect_no_div dwss_imperfect
  rw [hsafe]

/-- Archive "Corollary 1.3: Static safety with margin for imperfect trajectories
(no division)", including its fixed initial angular velocity and radius. -/
theorem dwss_imperfect_no_div_safe :
    ∀ A b Ω ε Δd p d o s ω r,
      Bounds A b 0 ε → (0 ≤ Δd ∧ Δd ≤ 1) →
      (ImperfectInitial Δd p d o s ∧ ω = 0 ∧ r = 1) →
        ∀ res ∈ SetM.run (dwss_imperfect_no_div A b Ω ε Δd p d o s ω r),
          0 < distanceSq res.positiobstaclen res.o := by
  intro A b Ω ε Δd p d o s ω r hb hΔ hi res hrun
  rw [dwss_imperfect_no_div_eq A b Ω ε Δd p d o s ω r hb.2.1] at hrun
  exact dwss_imperfect_safe A b Ω ε Δd p d o s ω r hb hΔ hi.1 res hrun


/-! ## Archive Corollary 1.1: Velocity-controlled passive safety -/

noncomputable def velocityResponse (V ε σ : ℝ) (i : Fin 2) :
    (Vec2 × Vec2 × Vec2 × ℝ × ℝ) × ℝ → ℝ :=
  fun ((p, _d, o, s, _ω), t) => σ * (p i - o i) - (ε - t) * (s + V)

theorem velocityResponse_hasPrime (V ε r σ : ℝ) (v : Vec2) (i : Fin 2) (D) :
    HasPrime (Evolvable.denotation (motionODE 0 r timeODEime)) D (velocityResponse V ε σ i)
      (fun ((_p, d, _o, s, _ω), _t) => s * (σ * d i + 1) + (V - σ * v i)) := by
  ode_deriv [velocityResponse, motionODtimeODEime]

theorem velocity_response_signed (V ε r σ : ℝ) (v : Vec2) (i : Fin 2)
    (hV : 0 ≤ V) (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2) (hσ : σ = 1 ∨ σ = -1) :
    (fun ((p, d, o, s, _ω), t) =>
      t = 0 ∧ UnitDirection d ∧ ε * (s + V) < σ * (p i - o i))
    [[evolve (motionODE 0 r timeODEime) (domain ε)]]
    (fun ((p, d, o, s, _ω), _t) =>
      0 ≤ s ∧ UnitDirection d ∧ 0 < σ * (p i - o i)) := by
  apply dC (cut := fun st => UnitDirection st.1.2.1)
  · exact fun st h => motion_unit_preserved 0 r ε v st h.2.1
  · rintro ⟨⟨p₀, d₀, o₀, s₀, ω₀⟩, t₀⟩ ⟨rfl, hd, hm⟩
      ⟨⟨p, d, o, s, ω⟩, t⟩ hrun
    have hstart : 0 < velocityResponse V ε σ i ((p₀, d₀, o₀, s₀, ω₀), 0) := by
      simpa [velocityResponse] using sub_pos.mpr hm
    have hend := dIgt (ode := (motionODE 0 r timeODEime))
      (domain := fun st => domain ε st ∧ UnitDirection st.1.2.1)
      (pre := fun st => 0 < velocityResponse V ε σ i st)
      (velocityResponse V ε σ i)
      (fun ((_p, d, _o, s, _ω), _t) => s * (σ * d i + 1) + (V - σ * v i))
      (velocityResponse_hasPrime V ε r σ v i _)
      (fun _ h => h)
      (fun st h => add_nonneg
        (mul_nonneg h.1.2 (signed_direction_nonneg σ i st.1.2.1 hσ h.2))
        (velocity_component_bound V σ v i hV hv hσ))
      ((p₀, d₀, o₀, s₀, ω₀), 0) hstart ((p, d, o, s, ω), t) hrun
    have hdom := dW (ode := (motionODE 0 r timeODEime))
      (domain := fun st => domain ε st ∧ UnitDirection st.1.2.1)
      (pre := fun _ => True) (fun _ h => h)
      ((p₀, d₀, o₀, s₀, ω₀), 0) trivial ((p, d, o, s, ω), t) hrun
    have hreserve := mul_nonneg (sub_nonneg.mpr hdom.1.1) (add_nonneg hdom.1.2 hV)
    exact ⟨hdom.1.2, hdom.2, by dsimp [velocityResponse] at hend; linarith⟩

@[reducible] def VelocityInv (p d o : Vec2) (s : ℝ) : Prop :=
  0 ≤ s ∧ UnitDirection d ∧ PassiveSafe p o s

@[reducible] def VelocityReady (V ε : ℝ) (p d o : Vec2) (s : ℝ) : Prop :=
  UnitDirection d ∧ (s = 0 ∨ VelocitySafe V ε p o s)

theorem velocity_phase (V ε r : ℝ) (hV : 0 ≤ V) (v p d o : Vec2) (s ω : ℝ)
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2) (hd : UnitDirection d)
    (hready : s = 0 ∨ VelocitySafe V ε p o s) :
    ∀ res ∈ SetM.run (evolve (motionODE 0 r timeODEime) (domain ε) ((p, d, o, s, ω), 0)),
      let ((pr, dr, or_, sr, _ω), _t) := res
      VelocityInv pr dr or_ sr := by
  rintro ⟨⟨pr, dr, or_, sr, ωr⟩, t⟩ hrun
  have hdom := dW (ode := (motionODE 0 r timeODEime)) (domain := domain ε)
    (pre := fun _ => True) (fun _ h => h)
    ((p, d, o, s, ω), 0) trivial ((pr, dr, or_, sr, ωr), t) hrun
  have hdr := motion_unit_preserved 0 r ε v
    ((p, d, o, s, ω), 0) hd ((pr, dr, or_, sr, ωr), t) hrun
  apply And.intro hdom.2 (And.intro hdr ?_)
  intro hpos
  rcases hready with rfl | hsafe
  · have hs := speed_upper 0 r ε 0 v le_rfl
      ((p, d, o, 0, ω), 0) le_rfl ((pr, dr, or_, sr, ωr), t) hrun
    exact False.elim (not_lt_of_ge hs hpos)
  · obtain ⟨i, σ, hσ, hm⟩ := signed_witness (ε * (s + V)) (p - o) hsafe
    have h := velocity_response_signed V ε r σ v i hV hv hσ
      ((p, d, o, s, ω), 0) ⟨rfl, hd, by simpa using hm⟩
      ((pr, dr, or_, sr, ωr), t) hrun
    exact (infNorm_pos_iff_distanceSq pr or_).mp
      (h.2.2.trans_le (by simpa using signed_le_infNorm (pr - or_) i σ hσ))

noncomputable def instantVelocityControl (V Ω ε : ℝ) (p _d o : Vec2) (s ω r : ℝ) :=
  velocityRobotControl V Ω ε p o s ω r

@[spec] theorem instantVelocityControl_spec (V Ω ε : ℝ) (p d o : Vec2) (s ω r : ℝ) :
    ⦃UnitDirection d⦄ instantVelocityControl V Ω ε p d o s ω r
    ⦃fun (s, _ω, _r, o) => VelocityReady V ε p d o s⦄ := by
  unfold instantVelocityControl velocityRobotControl
  vcgen
  constructor
  all_goals vcgen
  all_goals simp_all

noncomputable def velocityDyn (_V ε r : ℝ) (v p d o : Vec2) (s ω : ℝ) :=
  dyn ε 0 r v p d o s ω

@[spec] theorem velocityDyn_spec (V ε r : ℝ) (hV : 0 ≤ V) (v p d o : Vec2) (s ω : ℝ) :
    ⦃v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 ∧ VelocityReady V ε p d o s⦄
    velocityDyn V ε r v p d o s ω
    ⦃fun (p, d, o, s, _ω) => VelocityInv p d o s⦄ := by
  unfold velocityDyn dyn
  vcgen (errorOnMissingSpec := false)
  rename_i hpre
  simp only [SetM.wp_pure, binderNameHint]
  exact velocity_phase V ε r hV v p d o s ω hpre.1 hpre.2.1 hpre.2.2

noncomputable def dwps_velocity' (V Ω ε : ℝ) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) : SetM Result
    requires VelocityInv p d o s
    ensures res => VelocityInv res.positidirectobstacspeedeonn res.d res.o res.s
    := do
  let mut (p, d, o, s, ω, r, v) := (p, d, o, s, ω, r, v)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => VelocityInv p d o s do
    v ← ctrl_obs V
    let (s_new, ω_new, r_new, o_new) ← instantVelocityControl V Ω ε p d o s ω r
    s := s_new
    ω := ω_new
    r := r_new
    o := o_new
    (p, d, o, s, ω) ← velocityDyn V ε r v p d o s ω
  return { posdirobsspeedaclectiontion, d, o, s, ω, r, v }

theorem dwps_velocity_eq (V Ω ε : ℝ) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) :
    dwps_velocity V Ω ε p d o v s ω r = dwps_velocity' V Ω ε hV p d o v s ω r := by rfl

/-- Archive "Corollary 1.1: Velocity-controlled passive safety". -/
theorem dwps_velocity_safe :
    ∀ V Ω ε p d o v s ω r,
      (0 ≤ V ∧ 0 < ε) → Initial p d o s →
        ∀ res ∈ SetM.run (dwps_velocity V Ω ε p d o v s ω r),
          PassiveSafe res.positiobstacspeeden res.o res.s := by
  intro V Ω ε p d o v s ω r hb hi res hrun
  have hinit : VelocityInv p d o s := by
    rcases hi with ⟨rfl, _, hd⟩
    exact ⟨le_rfl, hd, by simp [PassiveSafe]⟩
  exact ((dwps_velocity'.spec V Ω ε hb.1 p d o v s ω r).le_wp hinit res hrun).2.2


/-! ## Archive Corollary 2: Velocity-controlled passive orientation safety -/

noncomputable def velocityAngularResponse (ε γ r σ : ℝ) :
    (Vec2 × Vec2 × Vec2 × ℝ × ℝ × ℝ) × ℝ → ℝ :=
  fun ((_p, _d, _o, s, _ω, β), t) => γ * |r| - σ * r * β - (ε - t) * s

theorem velocityAngularResponse_hasPrime (ε γ r σ : ℝ) (v : Vec2) (D) :
    HasPrime (Evolvable.denotation (orientationMotion 0 r v, timeODE)) D
      (velocityAngularResponse ε γ r σ)
      (fun ((_p, _d, _o, s, ω, _β), _t) => s - σ * r * ω) := by
  ode_deriv [velocityAngularResponse, orientationMotion, timeODE]

theorem velocity_angular_signed (ε γ r σ : ℝ) (v : Vec2)
    (hr : r ≠ 0) (hσ : σ = 1 ∨ σ = -1) :
    (fun st => curveError r st = 0 ∧ 0 < velocityAngularResponse ε γ r σ st)
    [[evolve (orientationMotion 0 r v, timeODE) (orientationDomain ε)]]
    (fun ((_p, _d, _o, _s, _ω, β), _t) => σ * r * β < γ * |r|) := by
  apply dC (cut := fun st => curveError r st = 0)
  · exact fun st h => orientation_curve 0 r ε v hr st h.1
  · intro st h res hrun
    have hend := dIgt (ode := (orientationMotion 0 r v, timeODE))
      (domain := fun st => orientationDomain ε st ∧ curveError r st = 0)
      (pre := fun st => 0 < velocityAngularResponse ε γ r σ st)
      (velocityAngularResponse ε γ r σ)
      (fun ((_p, _d, _o, s, ω, _β), _t) => s - σ * r * ω)
      (velocityAngularResponse_hasPrime ε γ r σ v _)
      (fun _ h => h) ?_ st h.2 res hrun
    · rcases res with ⟨⟨p, d, o, s, ω, β⟩, t⟩
      have hdom := dW (ode := (orientationMotion 0 r v, timeODE))
        (domain := fun st => orientationDomain ε st ∧ curveError r st = 0)
        (pre := fun _ => True) (fun _ h => h) st trivial ((p, d, o, s, ω, β), t) hrun
      have hreserve := mul_nonneg (sub_nonneg.mpr hdom.1.1) hdom.1.2
      dsimp [velocityAngularResponse] at hend ⊢
      linarith
    · rintro ⟨⟨p, d, o, s, ω, β⟩, t⟩ ⟨hdom, hcurve⟩
      dsimp [curveError] at hcurve
      rcases hσ with rfl | rfl <;> dsimp <;> nlinarith [hdom.2]

@[reducible] def VelocityOrientationInv (γ : ℝ) (p d o : Vec2)
    (s r β visible : ℝ) : Prop :=
  0 ≤ s ∧ UnitDirection d ∧ r ≠ 0 ∧
    (0 < s → 0 < distanceSq p o ∨ (¬0 < visible ∧ |β| < γ))

@[reducible] def VelocityOrientationReady (V ε γ : ℝ) (p d o : Vec2)
    (s r β visible : ℝ) : Prop :=
  UnitDirection d ∧ r ≠ 0 ∧ (s = 0 ∨
    (β = 0 ∧ (0 < visible → VelocitySafe V ε p o s) ∧ ε * s < γ * |r|))

theorem velocity_orientation_phase (V ε γ r visible : ℝ) (hV : 0 ≤ V)
    (v p d o : Vec2) (s ω β : ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2)
    (hcurve : ω * r = s) (hready : VelocityOrientationReady V ε γ p d o s r β visible) :
    ∀ res ∈ SetM.run (evolve (orientationMotion 0 r v, timeODE) (orientationDomain ε)
      ((p, d, o, s, ω, β), 0)),
      let ((pr, dr, or_, sr, _ω, βr), _t) := res
      VelocityOrientationInv γ pr dr or_ sr r βr visible := by
  rintro ⟨⟨pr, dr, or_, sr, ωr, βr⟩, t⟩ hrun
  rcases hready with ⟨hd, hr, hready⟩
  have hproj := orientation_projection 0 r ε v p d o s ω β 0
    ((pr, dr, or_, sr, ωr, βr), t) hrun
  have hdom := dW (ode := (motionODE 0 r timeODEime)) (domain := domain ε)
    (pre := fun _ => True) (fun _ h => h)
    ((p, d, o, s, ω), 0) trivial ((pr, dr, or_, sr, ωr), t) hproj
  have hdr := motion_unit_preserved 0 r ε v
    ((p, d, o, s, ω), 0) hd ((pr, dr, or_, sr, ωr), t) hproj
  apply And.intro hdom.2 (And.intro hdr (And.intro hr ?_))
  intro hpos
  rcases hready with rfl | ⟨rfl, hvis, hturn⟩
  · have hs := speed_upper 0 r ε 0 v le_rfl
      ((p, d, o, 0, ω), 0) le_rfl ((pr, dr, or_, sr, ωr), t) hproj
    exact False.elim (not_lt_of_ge hs hpos)
  · by_cases hvisible : 0 < visible
    · exact Or.inl ((velocity_phase V ε r hV v p d o s ω hv hd (.inr (hvis hvisible))
        ((pr, dr, or_, sr, ωr), t) hproj).2.2 hpos)
    · have hbound (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : σ * r * βr < γ * |r| := by
        apply velocity_angular_signed ε γ r σ v hr hσ
          ((p, d, o, s, ω, 0), 0) ?_ ((pr, dr, or_, sr, ωr, βr), t) hrun
        constructor
        · dsimp [curveError]
          nlinarith [hcurve]
        · dsimp [velocityAngularResponse]
          simp only [mul_zero, sub_zero]
          linarith
      have hab : |r * βr| < γ * |r| :=
        abs_lt.mpr ⟨by nlinarith [hbound (-1) (.inr rfl)],
          by nlinarith [hbound 1 (.inl rfl)]⟩
      rw [abs_mul] at hab
      have hβ : |βr| < γ := by nlinarith [abs_pos.mpr hr]
      exact Or.inr ⟨hvisible, hβ⟩

noncomputable def instantOrientationControl (V ε γ : ℝ) (p _d o : Vec2)
    (s ω r β visible : ℝ) :=
  velocityOrientationControl V ε γ p o s ω r β visible

@[spec] theorem instantOrientationControl_spec (V ε γ : ℝ) (p d o : Vec2)
    (s ω r β visible : ℝ) :
    ⦃UnitDirection d ∧ r ≠ 0⦄ instantOrientationControl V ε γ p d o s ω r β visible
    ⦃fun (s, _ω, r, o, β, visible) => VelocityOrientationReady V ε γ p d o s r β visible⦄ := by
  unfold instantOrientationControl velocityOrientationControl
  vcgen
  constructor
  all_goals vcgen
  all_goals simp_all

noncomputable def velocityOrientationStep (_V ε _γ r _visible : ℝ)
    (v p d o : Vec2) (s ω β : ℝ) :=
  evolve (orientationMotion 0 r v, timeODE) (orientationDomain ε) ((p, d, o, s, ω, β), 0)

@[spec] theorem velocityOrientationStep_spec (V ε γ r visible : ℝ) (hV : 0 ≤ V)
    (v p d o : Vec2) (s ω β : ℝ) :
    ⦃v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 ∧ ω * r = s ∧
      VelocityOrientationReady V ε γ p d o s r β visible⦄
    velocityOrientationStep V ε γ r visible v p d o s ω β
    ⦃fun ((p, d, o, s, _ω, β), _t) => VelocityOrientationInv γ p d o s r β visible⦄ := by
  exact ⟨fun h => velocity_orientation_phase V ε γ r visible hV
    v p d o s ω β h.1 h.2.1 h.2.2⟩

noncomputable def dwpos_velocity' (V ε γ : ℝ) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r β visible : ℝ) :
    SetM OrientationResult
    requires VelocityOrientationInv γ p d o s r β visible
    ensures res =>
      VelocityOrientationInv γ res.positidirectobstacspeedeonn res.d res.o res.s res.r res.β res.visible
    := do
  let mut (p, d, o, s, ω, r, v, β, visible) := (p, d, o, s, ω, r, v, β, visible)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => VelocityOrientationInv γ p d o s r β visible do
    v ← ctrl_obs V
    let (s_new, ω_new, r_new, o_new, β_new, visible_new) ←
      instantOrientationControl V ε γ p d o s ω r β visible
    s := s_new
    ω := ω_new
    r := r_new
    o := o_new
    β := β_new
    visible := visible_new
    ω ← choose ℝ
    ensure (ω * r = s)
    let (res, _t) ← velocityOrientationStep V ε γ r visible v p d o s ω β
    (p, d, o, s, ω, β) := res
  return { posdirobsspeedaclectiontion, d, o, s, ω, r, v, β, visible }

theorem dwpos_velocity_eq (V ε γ : ℝ) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r β visible : ℝ) :
    dwpos_velocity V ε γ p d o v s ω r β visible =
      dwpos_velocity' V ε γ hV p d o v s ω r β visible := by rfl

/-- Archive "Corollary 2: Velocity-controlled passive orientation safety". -/
theorem dwpos_velocity_safe :
    ∀ V ε γ p d o v s ω r β visible,
      (0 ≤ V ∧ 0 < ε ∧ 0 < γ) → (Initial p d o s ∧ β = 0 ∧ r ≠ 0) →
        ∀ res ∈ SetM.run (dwpos_velocity V ε γ p d o v s ω r β visible),
          0 < res.speed → 0 < distanceSq res.positiobstaclen res.o ∨
            (¬0 < res.visible ∧ |res.β| < γ) := by
  intro V ε γ p d o v s ω r β visible hb hi res hrun
  have hinit : VelocityOrientationInv γ p d o s r β visible := by
    rcases hi with ⟨⟨rfl, _, hd⟩, _, hr⟩
    exact ⟨le_rfl, hd, hr, by simp⟩
  exact ((dwpos_velocity'.spec V ε γ hb.1 p d o v s ω r β visible).le_wp
    hinit res hrun).2.2.2

/-!
## Corrected Theorem 10: Safety with Initial Obstacle-Velocity Bounds
-/

namespace Theorem10

def projectObstacle (i : Obstacle) :
    ((Vec2 × Vec2 × ℝ × ℝ) × (Obstacle → Vec2)) × ℝ →
      (Vec2 × Vec2 × Vec2 × ℝ × ℝ) × ℝ :=
  fun (((p, d, s, ω), o), t) => ((p, d, o i, s, -ω), t)

/-- Negating angular velocity and radius maps the printed negative-sign robot
equation to the ordinary motion equation used by the actual-acceleration proof.
Only active obstacle coordinates are projected. -/
theorem obstacle_projection (ε a r : ℝ) (O : Set Obstacle) (v : Obstacle → Vec2)
    (p d : Vec2) (o : Obstacle → Vec2) (s ω : ℝ) (i : Obstacle) (hi : i ∈ O) :
    ∀ res ∈ SetM.run (evolve ((robotMotionNobs a r, obstaclesMotionNobs O v), timeODE)
      (nobsDomain ε) (((p, d, s, ω), o), 0)),
      projectObstacle i res ∈ SetM.run (evolve (motionODE a (-r) (v itimeODEime) (domain ε)
        ((p, d, o i, s, -ω), 0)) := by
  exact (evolveSemantic_spec
    (Evolvable.denotation ((robotMotionNobs a r, obstaclesMotionNobs O v), timeODE))
    (nobsDomain ε) (((p, d, s, ω), o), 0)).le_wp (by
    intro T hT path hevol
    apply SemanticODE.mem_evolveSemantic _ (domain ε) ((p, d, o i, s, -ω), 0) T
      (fun t => projectObstacle i (path t)) hT
    constructor
    · exact congrArg (projectObstacle i) hevol.1
    · constructor
      · intro t ht
        have h := hevol.2.1 t ht
        exact ⟨h.2, h.1⟩
      · constructor
        · intro t ht
          have hr := hevol.2.2.1.1 t ht
          have ho := hevol.2.2.1.2 t ht i hi
          have hp := OdeDeriv.hasDerivWithinAt_fst hr
          have hrest := OdeDeriv.hasDerivWithinAt_snd hr
          have hd := OdeDeriv.hasDerivWithinAt_fst hrest
          have hsw := OdeDeriv.hasDerivWithinAt_snd hrest
          have hs := OdeDeriv.hasDerivWithinAt_fst hsw
          have hw := OdeDeriv.hasDerivWithinAt_neg_apply (OdeDeriv.hasDerivWithinAt_snd hsw)
          simpa [projectObstacle, robotMotionNobs, motionODE, obstaclesMotionNobs, div_neg] using
            hp.prodMk (hd.prodMk (ho.prodMk (hs.prodMk hw)))
        · exact hevol.2.2.2)

@[reducible]
def VelocityBounds (O : Set Obstacle) (V : Obstacle → ℝ) (v : Obstacle → Vec2) : Prop :=
  ∀ i ∈ O, ‖v i‖ ≤ V i

noncomputable def obstacleControl' (O : Set Obstacle) (V : Obstacle → ℝ)
    (v : Obstacle → Vec2) : SetM (Obstacle → Vec2)
    requires VelocityBounds O V v
    ensures v => VelocityBounds O V v
    := do
  let mut v := v
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => VelocityBounds O V v do
    let i ← chooseFrom O
    let vi ← choose Vec2
    ensure (‖vi‖ ≤ V i)
    v := Function.update v i vi
  return v

theorem obstacleControl_eq (O : Set Obstacle) (V : Obstacle → ℝ) (v : Obstacle → Vec2) :
    ctrl_o_nobs O V v = obstacleControl' O V v := by rfl

@[spec] theorem obstacleControl_spec (O : Set Obstacle) (V : Obstacle → ℝ)
    (v : Obstacle → Vec2) :
    ⦃VelocityBounds O V v⦄ ctrl_o_nobs O V v ⦃fun v => VelocityBounds O V v⦄ :=
  obstacleControl'.spec O V v

theorem velocity_sq (V : ℝ) (v : Vec2) (hV : 0 ≤ V) (hv : ‖v‖ ≤ V) :
    v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 := by
  have h := (sq_le_sq₀ (norm_nonneg v) hV).mpr hv
  simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using h

noncomputable def unitEnergy :
    ((Vec2 × Vec2 × ℝ × ℝ) × (Obstacle → Vec2)) × ℝ → ℝ :=
  fun (((_p, d, _s, _ω), _o), _t) => d 0 ^ 2 + d 1 ^ 2 - 1

theorem unit_preserved (ε a r : ℝ) (O : Set Obstacle) (v : Obstacle → Vec2) :
    (fun (((_p, d, _s, _ω), _o), _t) => UnitDirection d)
    [[evolve ((robotMotionNobs a r, obstaclesMotionNobs O v), timeODE) (nobsDomain ε)]]
    (fun (((_p, d, _s, _ω), _o), _t) => UnitDirection d) := by
  have hprime : HasPrime
      (Evolvable.denotation ((robotMotionNobs a r, obstaclesMotionNobs O v), timeODE))
      (nobsDomain ε) unitEnergy (fun _ => 0) := by
    ode_deriv [unitEnergy, robotMotionNobs, obstaclesMotionNobs, timeODE, perp]
  simpa only [unitEnergy, sub_eq_zero, UnitDirection] using
    (dIeq (ode := ((robotMotionNobs a r, obstaclesMotionNobs O v), timeODE))
      (domain := nobsDomain ε)
      (pre := fun (((_p, d, _s, _ω), _o), _t) => UnitDirection d)
      unitEnergy (fun _ => 0) hprime (fun _ h => sub_eq_zero.mpr h) (fun _ _ => rfl))

@[reducible]
def PhysicalInv (b : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ)
    (p d : Vec2) (o : Obstacle → Vec2) (s : ℝ) : Prop :=
  0 ≤ s ∧ UnitDirection d ∧
    ∀ i ∈ O, 0 < s → stopDist b s + V i * s / b < infNorm (p - o i)

@[reducible]
def Ready (b ε : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ)
    (p d : Vec2) (o : Obstacle → Vec2) (s a : ℝ) : Prop :=
  (a = -b ∧ PhysicalInv b O V p d o s) ∨
  (s = 0 ∧ a = 0 ∧ UnitDirection d) ∨
  (-b ≤ a ∧ 0 ≤ s ∧ UnitDirection d ∧ SafeNobs b ε O V p o s a)

noncomputable def robotControl (A b Ω ε : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ)
    (p _d : Vec2) (o : Obstacle → Vec2) (s ω r : ℝ) :=
  ctrl_r_nobs A b Ω ε O V p o s ω r

@[spec] theorem robotControl_spec (A b Ω ε : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ)
    (p d : Vec2) (o : Obstacle → Vec2) (s ω r : ℝ) :
    ⦃PhysicalInv b O V p d o s⦄ robotControl A b Ω ε O V p d o s ω r
    ⦃fun (a, _ω, _r) => Ready b ε O V p d o s a⦄ := by
  unfold robotControl ctrl_r_nobs
  vcgen
  constructor
  · vcgen
    simp_all
  · vcgen
    constructor
    all_goals vcgen
    all_goals simp_all

theorem ready_direction (b ε : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ)
    (p d : Vec2) (o : Obstacle → Vec2) (s a : ℝ)
    (hready : Ready b ε O V p d o s a) : UnitDirection d := by
  rcases hready with ⟨_, _, hd, _⟩ | ⟨_, _, hd⟩ | ⟨_, _, hd, _⟩ <;> exact hd

theorem dynamics_preserved (b ε a r : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ)
    (v : Obstacle → Vec2) (p d : Vec2) (o : Obstacle → Vec2) (s ω : ℝ)
    (hb : 0 < b) (hε : 0 < ε) (hV : ∀ i ∈ O, 0 ≤ V i)
    (hv : VelocityBounds O V v) (hready : Ready b ε O V p d o s a) :
    ∀ res ∈ SetM.run (evolve ((robotMotionNobs a r, obstaclesMotionNobs O v), timeODE)
      (nobsDomain ε) (((p, d, s, ω), o), 0)),
      let (((pr, dr, sr, _ωr), or_), _t) := res
      PhysicalInv b O V pr dr or_ sr := by
  rintro ⟨⟨⟨pr, dr, sr, ωr⟩, or_⟩, t⟩ hrun
  have hdom := dW (ode := ((robotMotionNobs a r, obstaclesMotionNobs O v), timeODE))
    (domain := nobsDomain ε) (pre := fun _ => True) (fun _ h => h)
    (((p, d, s, ω), o), 0) trivial (((pr, dr, sr, ωr), or_), t) hrun
  have hd := unit_preserved ε a r O v (((p, d, s, ω), o), 0)
    (ready_direction b ε O V p d o s a hready) (((pr, dr, sr, ωr), or_), t) hrun
  apply And.intro hdom.1 (And.intro hd ?_)
  intro i hi hpos
  have hproj := obstacle_projection ε a r O v p d o s ω i hi (((pr, dr, sr, ωr), or_), t) hrun
  have hlocal : ActualReady b (V i) ε p d (o i) s a := by
    rcases hready with ⟨ha, hs, hd, hclear⟩ | ⟨hs, ha, hd⟩ | ⟨ha, hs, hd, hsafe⟩
    · exact Or.inl ⟨ha, hs, hd, hclear i hi⟩
    · exact Or.inr (Or.inl ⟨hs, ha, hd⟩)
    · exact Or.inr (Or.inr ⟨ha, hs, hd, hsafe i hi⟩)
  have hdy : (pr, dr, or_ i, sr, -ωr) ∈
      SetM.run (actualDyn b (V i) ε a (-r) (v i) p d (o i) s (-ω)) := by
    unfold actualDyn dyn
    apply run_bind _ _ ((pr, dr, or_ i, sr, -ωr), t) _ hproj
    exact Set.mem_singleton _
  have hinv := (actualDyn_spec b (V i) ε a (-r) hb (hV i hi) hε
    (v i) p d (o i) s (-ω)).le_wp ⟨velocity_sq (V i) (v i) (hV i hi) (hv i hi), hlocal⟩ _ hdy
  exact hinv.2.2 hpos

noncomputable def dynamics (_b ε a r : ℝ) (O : Set Obstacle) (_V : Obstacle → ℝ)
    (v : Obstacle → Vec2) (p d : Vec2) (o : Obstacle → Vec2) (s ω : ℝ) :=
  dyn_nobs ε a r O v p d o s ω

@[spec] theorem dynamics_spec (b ε a r : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ)
    (v : Obstacle → Vec2) (p d : Vec2) (o : Obstacle → Vec2) (s ω : ℝ)
    (hb : 0 < b) (hε : 0 < ε) (hV : ∀ i ∈ O, 0 ≤ V i) :
    ⦃VelocityBounds O V v ∧ Ready b ε O V p d o s a⦄ dynamics b ε a r O V v p d o s ω
    ⦃fun (p, d, o, s, _ω) => PhysicalInv b O V p d o s⦄ := by
  unfold dynamics dyn_nobs
  vcgen (errorOnMissingSpec := false)
  rename_i hpre
  simp only [SetM.wp_pure, binderNameHint]
  exact dynamics_preserved b ε a r O V v p d o s ω hb hε hV hpre.1 hpre.2

noncomputable def dwnobs' (A b Ω ε : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ)
    (p d : Vec2) (o v : Obstacle → Vec2) (s ω r : ℝ)
    (hb : 0 < b) (hε : 0 < ε) (hV : ∀ i ∈ O, 0 ≤ V i) :
    SetM NobsResult
    requires PhysicalInv b O V p d o s ∧ VelocityBounds O V v
    ensures res => PhysicalInv b O V res.p res.d res.o res.s ∧ VelocityBounds O V res.v
    := do
  let mut (p, d, o, s, ω, r, v) := (p, d, o, s, ω, r, v)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => PhysicalInv b O V p d o s ∧ VelocityBounds O V v do
    v ← ctrl_o_nobs O V v
    let (a, ω_new, r_new) ← robotControl A b Ω ε O V p d o s ω r
    ω := ω_new
    r := r_new
    (p, d, o, s, ω) ← dynamics b ε a r O V v p d o s ω
  return { p, d, o, s, ω, r, v }

theorem dwnobs_eq (A b Ω ε : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ)
    (p d : Vec2) (o v : Obstacle → Vec2) (s ω r : ℝ)
    (hb : 0 < b) (hε : 0 < ε) (hV : ∀ i ∈ O, 0 ≤ V i) :
    dwnobs A b Ω ε O V p d o v s ω r = dwnobs' A b Ω ε O V p d o v s ω r hb hε hV := by rfl

/-- A corrected version of Theorem 10 for exactly the same hybrid program.
The extra premise bounds every initially active obstacle velocity. It is not
the printed journal claim, refuted in `Counterexample.lean`. -/
theorem safe_of_initial_velocity_bounds :
    ∀ A b Ω ε (O : Set Obstacle) (V : Obstacle → ℝ)
      (p d : Vec2) (o v : Obstacle → Vec2) s ω r,
      (0 ≤ A ∧ 0 < b ∧ 0 ≤ Ω ∧ 0 < ε) → (∀ i ∈ O, 0 ≤ V i) →
      (s = 0 ∧ r ≠ 0 ∧ UnitDirection d) → (∀ i ∈ O, ‖v i‖ ≤ V i) →
        ∀ res ∈ SetM.run (dwnobs A b Ω ε O V p d o v s ω r),
          res.s ≠ 0 → ∀ i ∈ O, 0 < infNorm (res.p - res.o i) := by
  intro A b Ω ε O V p d o v s ω r hbounds hV hinit hv res hrun hspeed i hi
  rw [dwnobs_eq A b Ω ε O V p d o v s ω r hbounds.2.1 hbounds.2.2.2 hV] at hrun
  have hstart : PhysicalInv b O V p d o s ∧ VelocityBounds O V v := by
    rcases hinit with ⟨rfl, _, hd⟩
    exact ⟨⟨le_rfl, hd, by simp⟩, hv⟩
  have hinv := (dwnobs'.spec A b Ω ε O V p d o v s ω r hbounds.2.1 hbounds.2.2.2 hV).le_wp
    hstart res hrun
  have hpos : 0 < res.s := lt_of_le_of_ne hinv.1.1 hspeed.symm
  have hclear := hinv.1.2.2 i hi hpos
  have hstop : 0 ≤ stopDist b res.s :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hbounds.2.1.le)
  have hmove := div_nonneg (mul_nonneg (hV i hi) hinv.1.1) hbounds.2.1.le
  linarith

end Theorem10
end IJRR17
