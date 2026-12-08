import CPSLib.Examples.IJRR17.Direct.Proof
import CPSLib.Examples.IJRR17.Extra.Model

/-!
# Independent Proofs of the IJRR17 Corollaries

No challenge module is imported.
-/

open CPSLib Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true

namespace IJRR17.Direct

/-- Archive "Corollary 1.2: Static safety with margin for imperfect trajectories":
the squared direction length is within `Δd` of one. -/
@[reducible]
def ApproxDirection (Δd : ℝ) (d : Vec2) : Prop :=
  1 - Δd ≤ d 0 ^ 2 + d 1 ^ 2 ∧ d 0 ^ 2 + d 1 ^ 2 ≤ 1 + Δd

/-- `ImperfectInitial` in polynomial form. -/
@[reducible]
def ImperfectInitialSq (Δd : ℝ) (p d o : Vec2) (s : ℝ) : Prop :=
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
    [[evolve (motionODE a r 0, timeODE) (domain ε)]]
    (fun st => ApproxDirection Δd st.1.2.1) := by
  intro initial hpre final hrun
  have hp : HasPrime (Evolvable.denotation (motionODE a r 0, timeODE)) (domain ε)
      (fun st => directionEnergy st - directionEnergy initial) (fun _ => 0) := by
    ode_deriv [directionEnergy, motionODE, robotMotionODE, timeODE, perp]
  have heq := dIeq (ode := (motionODE a r 0, timeODE)) (domain := domain ε)
    (pre := fun st => directionEnergy st - directionEnergy initial = 0)
    (fun st => directionEnergy st - directionEnergy initial) (fun _ => 0) hp
    (fun _ h => h) (fun _ _ => rfl) initial (sub_self _) final hrun
  dsimp [directionEnergy, ApproxDirection] at hpre heq ⊢
  constructor <;> linarith

noncomputable def imperfectResponse (A b ε Δd σ : ℝ) (i : Fin 2) :
    (Vec2 × Vec2 × ℝ × ℝ × Vec2) × ℝ → ℝ :=
  fun ((p, _d, s, _ω, o), t) => σ * (p i - o i) - (1 + Δd) * stopDist b s -
    (1 + Δd) * (A / b + 1) * (A / 2 * (ε - t) ^ 2 + (ε - t) * s)

theorem imperfectResponse_hasPrime (A b ε Δd r σ : ℝ) (i : Fin 2) (D) :
    HasPrime (Evolvable.denotation (motionODE A r 0, timeODE)) D
      (imperfectResponse A b ε Δd σ i)
      (fun ((_p, d, s, _ω, _o), _t) => s * (σ * d i + (1 + Δd))) := by
  ode_deriv [imperfectResponse, stopDist, motionODE, robotMotionODE, timeODE]

theorem imperfect_response_signed (b ε Δd a r σ : ℝ) (i : Fin 2) (hb : 0 < b)
    (hΔ : 0 ≤ Δd) (ha : a = -b ∨ 0 ≤ a) (hσ : σ = 1 ∨ σ = -1) :
    (fun ((p, d, s, _ω, o), t) => t = 0 ∧ ApproxDirection Δd d ∧
      (1 + Δd) * stoppingMargin a b 0 ε s < σ * (p i - o i))
    [[evolve (motionODE a r 0, timeODE) (domain ε)]]
    (fun ((p, d, s, _ω, o), _t) =>
      0 ≤ s ∧ ApproxDirection Δd d ∧ (1 + Δd) * stopDist b s < σ * (p i - o i)) := by
  apply dC (cut := fun st => ApproxDirection Δd st.1.2.1)
  · exact fun st h => approximate_direction_preserved Δd a r ε st h.2.1
  · rintro ⟨⟨p₀, d₀, s₀, ω₀, o₀⟩, t₀⟩ ⟨rfl, hd, hmargin⟩
      ⟨⟨p, d, s, ω, o⟩, t⟩ hrun
    have hstart : 0 < imperfectResponse a b ε Δd σ i ((p₀, d₀, s₀, ω₀, o₀), 0) := by
      dsimp [imperfectResponse, stoppingMargin] at hmargin ⊢
      simp only [zero_mul, zero_div, add_zero, sub_zero] at hmargin ⊢
      nlinarith
    have hend := dIgt (ode := (motionODE a r 0, timeODE))
      (domain := fun st => domain ε st ∧ ApproxDirection Δd st.1.2.1)
      (pre := fun st => 0 < imperfectResponse a b ε Δd σ i st)
      (imperfectResponse a b ε Δd σ i)
      (fun ((_p, d, s, _ω, _o), _t) => s * (σ * d i + (1 + Δd)))
      (imperfectResponse_hasPrime a b ε Δd r σ i _)
      (fun _ h => h)
      (fun st h => mul_nonneg h.1.2
        (approximate_direction_component Δd σ i st.1.2.1 hΔ hσ h.2))
      ((p₀, d₀, s₀, ω₀, o₀), 0) hstart ((p, d, s, ω, o), t) hrun
    have hdom := dW (ode := (motionODE a r 0, timeODE))
      (domain := fun st => domain ε st ∧ ApproxDirection Δd st.1.2.1)
      (pre := fun _ => True) (fun _ h => h)
      ((p₀, d₀, s₀, ω₀, o₀), 0) trivial ((p, d, s, ω, o), t) hrun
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
    ImperfectInitialSq Δd p d o s → ImperfectInv b Δd p d o s := by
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
  all_goals simp_all (config := { zetaDelta := true })

theorem imperfect_clearance (b ε Δd a r : ℝ) (hb : 0 < b) (hΔ : 0 ≤ Δd)
    (ha : a = -b ∨ 0 ≤ a) (p d o : Vec2) (s ω : ℝ)
    (hd : ApproxDirection Δd d) (hsafe : ImperfectSafe a b ε Δd p o s) :
    ∀ res ∈ SetM.run (evolve (motionODE a r 0, timeODE) (domain ε) ((p, d, s, ω, o), 0)),
      let ((pr, dr, sr, _ω, or_), _t) := res
      ImperfectInv b Δd pr dr or_ sr := by
  obtain ⟨i, σ, hσ, hmargin⟩ :=
    signed_witness ((1 + Δd) * stoppingMargin a b 0 ε s) (p - o) hsafe
  rintro ⟨⟨pr, dr, sr, ωr, or_⟩, t⟩ hrun
  have h := imperfect_response_signed b ε Δd a r σ i hb hΔ ha hσ
    ((p, d, s, ω, o), 0) ⟨rfl, hd, by simpa using hmargin⟩
    ((pr, dr, sr, ωr, or_), t) hrun
  exact ⟨h.1, h.2.1, h.2.2.trans_le
    (by simpa using signed_le_infNorm (pr - or_) i σ hσ)⟩

noncomputable def imperfectDyn (_A _b ε _Δd a r : ℝ) (v p d o : Vec2) (s ω : ℝ) :=
  dyn ε a r v p d o s ω

@[spec] theorem imperfectDyn_spec (A b ε Δd a r : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (hΔ : 0 ≤ Δd) (v p d o : Vec2) (s ω : ℝ) :
    ⦃v = 0 ∧ ImperfectReady A b ε Δd p d o s a⦄
    imperfectDyn A b ε Δd a r v p d o s ω
    ⦃fun ((p, d, s, _ω, o), _) => ImperfectInv b Δd p d o s⦄ := by
  constructor
  intro hpre
  rcases hpre with ⟨rfl, hready⟩
  rcases hready with ⟨rfl, hs, hd, hclear⟩ | ⟨rfl, rfl, hs, hd, hclear⟩ |
    ⟨rfl, hs, hd, hsafe⟩
  · exact imperfect_clearance b ε Δd (-b) r hb hΔ (.inl rfl) p d o s ω hd
      (by simpa [ImperfectSafe, stoppingMargin, hb.ne'] using hclear)
  · exact imperfect_clearance b ε Δd 0 r hb hΔ (.inr le_rfl) p d o 0 ω hd
      (by simpa [ImperfectSafe, stoppingMargin, stopDist] using hclear)
  · exact imperfect_clearance b ε Δd a r hb hΔ (.inr hA) p d o s ω hd hsafe

noncomputable def dynamicWindowSS_imperfect' (A b Ω ε Δd : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (hΔ : 0 ≤ Δd) (p d o : Vec2) (s ω r : ℝ) :
    SetM Result
    requires ImperfectInv b Δd p d o s
    ensures res => ImperfectInv b Δd res.robot.pos res.robot.dir res.posObs res.robot.speed
    := do
  let mut (p, d, o, s, ω, r, v, a) := (p, d, o, s, ω, r, (0 : Vec2), 0)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => ImperfectInv b Δd p d o s do
    let (pMeasured, sMeasured) ← pure (p, s)
    v ← pure 0
    (a, ω, r, o) ← imperfectControl A b Ω ε Δd pMeasured d o s sMeasured ω r
    let aActual ← pure a
    ((p, d, s, ω, o), _) ← imperfectDyn A b ε Δd aActual r v p d o s ω
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v }

theorem dwss_imperfect_eq (A b Ω ε Δd : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (hΔ : 0 ≤ Δd) (p d o : Vec2) (s ω r : ℝ) :
    dynamicWindowSS_imperfect A b Ω ε Δd ⟨p, d, s, ω⟩ o r =
      dynamicWindowSS_imperfect' A b Ω ε Δd hA hb hΔ p d o s ω r := by rfl

/-- Archive "Corollary 1.2: Static safety with margin for imperfect trajectories". -/
theorem dynamicWindowSS_imperfect_safe_sq :
    ∀ A b Ω ε Δd p d o s ω r,
      Bounds A b 0 ε → (0 ≤ Δd ∧ Δd ≤ 1) → ImperfectInitialSq Δd p d o s →
        ∀ res ∈ SetM.run (dynamicWindowSS_imperfect A b Ω ε Δd ⟨p, d, s, ω⟩ o r),
          0 < distanceSq res.robot.pos res.posObs := by
  intro A b Ω ε Δd p d o s ω r hb hΔ hi res hrun
  exact imperfect_separated b Δd hb.2.1 hΔ.1 _ _ _ _
    ((dynamicWindowSS_imperfect'.spec A b Ω ε Δd hb.1 hb.2.1 hΔ.1 p d o s ω r).le_wp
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
    dynamicWindowSS_imperfectNoDiv A b Ω ε Δd ⟨p, d, s, ω⟩ o r =
      dynamicWindowSS_imperfect A b Ω ε Δd ⟨p, d, s, ω⟩ o r := by
  have hsafe : (fun p o s (_ : ℝ) => ImperfectSafeNoDiv A b ε Δd p o s) =
      (fun p o s (_ : ℝ) => ImperfectSafe A b ε Δd p o s) := by
    funext p o s _
    exact propext (imperfectSafeNoDiv_iff A b ε Δd p o s hb)
  unfold dynamicWindowSS_imperfectNoDiv dynamicWindowSS_imperfect
  rw [hsafe]

/-- Archive "Corollary 1.3: Static safety with margin for imperfect trajectories
(no division)", including its fixed initial angular velocity and radius. -/
theorem dynamicWindowSS_imperfectNoDiv_safe_sq :
    ∀ A b Ω ε Δd p d o s ω r,
      Bounds A b 0 ε → (0 ≤ Δd ∧ Δd ≤ 1) →
      (ImperfectInitialSq Δd p d o s ∧ ω = 0 ∧ r = 1) →
        ∀ res ∈ SetM.run (dynamicWindowSS_imperfectNoDiv A b Ω ε Δd ⟨p, d, s, ω⟩ o r),
          0 < distanceSq res.robot.pos res.posObs := by
  intro A b Ω ε Δd p d o s ω r hb hΔ hi res hrun
  rw [dwss_imperfect_no_div_eq A b Ω ε Δd p d o s ω r hb.2.1] at hrun
  exact dynamicWindowSS_imperfect_safe_sq A b Ω ε Δd p d o s ω r hb hΔ hi.1 res hrun

/-! ## Archive Corollary 1.1: Velocity-controlled passive safety -/

noncomputable def velocityResponse (V ε σ : ℝ) (i : Fin 2) :
    (Vec2 × Vec2 × ℝ × ℝ × Vec2) × ℝ → ℝ :=
  fun ((p, _d, s, _ω, o), t) => σ * (p i - o i) - (ε - t) * (s + V)

theorem velocityResponse_hasPrime (V ε r σ : ℝ) (v : Vec2) (i : Fin 2) (D) :
    HasPrime (Evolvable.denotation (motionODE 0 r v, timeODE)) D (velocityResponse V ε σ i)
      (fun ((_p, d, s, _ω, _o), _t) => s * (σ * d i + 1) + (V - σ * v i)) := by
  ode_deriv [velocityResponse, motionODE, robotMotionODE, timeODE]

theorem velocity_response_signed (V ε r σ : ℝ) (v : Vec2) (i : Fin 2)
    (hV : 0 ≤ V) (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2) (hσ : σ = 1 ∨ σ = -1) :
    (fun ((p, d, s, _ω, o), t) =>
      t = 0 ∧ UnitDirectionSq d ∧ ε * (s + V) < σ * (p i - o i))
    [[evolve (motionODE 0 r v, timeODE) (domain ε)]]
    (fun ((p, d, s, _ω, o), _t) =>
      0 ≤ s ∧ UnitDirectionSq d ∧ 0 < σ * (p i - o i)) := by
  apply dC (cut := fun st => UnitDirectionSq st.1.2.1)
  · exact fun st h => motion_unit_preserved 0 r ε v st h.2.1
  · rintro ⟨⟨p₀, d₀, s₀, ω₀, o₀⟩, t₀⟩ ⟨rfl, hd, hm⟩
      ⟨⟨p, d, s, ω, o⟩, t⟩ hrun
    have hstart : 0 < velocityResponse V ε σ i ((p₀, d₀, s₀, ω₀, o₀), 0) := by
      simpa [velocityResponse] using sub_pos.mpr hm
    have hend := dIgt (ode := (motionODE 0 r v, timeODE))
      (domain := fun st => domain ε st ∧ UnitDirectionSq st.1.2.1)
      (pre := fun st => 0 < velocityResponse V ε σ i st)
      (velocityResponse V ε σ i)
      (fun ((_p, d, s, _ω, _o), _t) => s * (σ * d i + 1) + (V - σ * v i))
      (velocityResponse_hasPrime V ε r σ v i _)
      (fun _ h => h)
      (fun st h => add_nonneg
        (mul_nonneg h.1.2 (signed_direction_nonneg σ i st.1.2.1 hσ h.2))
        (velocity_component_bound V σ v i hV hv hσ))
      ((p₀, d₀, s₀, ω₀, o₀), 0) hstart ((p, d, s, ω, o), t) hrun
    have hdom := dW (ode := (motionODE 0 r v, timeODE))
      (domain := fun st => domain ε st ∧ UnitDirectionSq st.1.2.1)
      (pre := fun _ => True) (fun _ h => h)
      ((p₀, d₀, s₀, ω₀, o₀), 0) trivial ((p, d, s, ω, o), t) hrun
    have hreserve := mul_nonneg (sub_nonneg.mpr hdom.1.1) (add_nonneg hdom.1.2 hV)
    exact ⟨hdom.1.2, hdom.2, by dsimp [velocityResponse] at hend; linarith⟩

@[reducible] def VelocityInv (p d o : Vec2) (s : ℝ) : Prop :=
  0 ≤ s ∧ UnitDirectionSq d ∧ PassiveSafeSq p o s

@[reducible] def VelocityReady (V ε : ℝ) (p d o : Vec2) (s : ℝ) : Prop :=
  UnitDirectionSq d ∧ (s = 0 ∨ VelocitySafe V ε p o s)

theorem velocity_phase (V ε r : ℝ) (hV : 0 ≤ V) (v p d o : Vec2) (s ω : ℝ)
    (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2) (hd : UnitDirectionSq d)
    (hready : s = 0 ∨ VelocitySafe V ε p o s) :
    ∀ res ∈ SetM.run (evolve (motionODE 0 r v, timeODE) (domain ε) ((p, d, s, ω, o), 0)),
      let ((pr, dr, sr, _ω, or_), _t) := res
      VelocityInv pr dr or_ sr := by
  rintro ⟨⟨pr, dr, sr, ωr, or_⟩, t⟩ hrun
  have hdom := dW (ode := (motionODE 0 r v, timeODE)) (domain := domain ε)
    (pre := fun _ => True) (fun _ h => h)
    ((p, d, s, ω, o), 0) trivial ((pr, dr, sr, ωr, or_), t) hrun
  have hdr := motion_unit_preserved 0 r ε v
    ((p, d, s, ω, o), 0) hd ((pr, dr, sr, ωr, or_), t) hrun
  apply And.intro hdom.2 (And.intro hdr ?_)
  intro hpos
  rcases hready with rfl | hsafe
  · have hs := speed_upper 0 r ε 0 v le_rfl
      ((p, d, 0, ω, o), 0) le_rfl ((pr, dr, sr, ωr, or_), t) hrun
    exact False.elim (not_lt_of_ge hs hpos)
  · obtain ⟨i, σ, hσ, hm⟩ := signed_witness (ε * (s + V)) (p - o) hsafe
    have h := velocity_response_signed V ε r σ v i hV hv hσ
      ((p, d, s, ω, o), 0) ⟨rfl, hd, by simpa using hm⟩
      ((pr, dr, sr, ωr, or_), t) hrun
    exact (infNorm_pos_iff_distanceSq pr or_).mp
      (h.2.2.trans_le (by simpa using signed_le_infNorm (pr - or_) i σ hσ))

noncomputable def instantVelocityControl (V Ω ε : ℝ) (p _d o : Vec2) (s ω r : ℝ) :=
  velocityRobotControl V Ω ε p o s ω r

@[spec] theorem instantVelocityControl_spec (V Ω ε : ℝ) (p d o : Vec2) (s ω r : ℝ) :
    ⦃UnitDirectionSq d⦄ instantVelocityControl V Ω ε p d o s ω r
    ⦃fun (s, _ω, _r, o) => VelocityReady V ε p d o s⦄ := by
  unfold instantVelocityControl velocityRobotControl
  vcgen
  all_goals simp_all (config := { zetaDelta := true })

noncomputable def velocityDyn (_V ε r : ℝ) (v p d o : Vec2) (s ω : ℝ) :=
  dyn ε 0 r v p d o s ω

@[spec] theorem velocityDyn_spec (V ε r : ℝ) (hV : 0 ≤ V) (v p d o : Vec2) (s ω : ℝ) :
    ⦃v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 ∧ VelocityReady V ε p d o s⦄
    velocityDyn V ε r v p d o s ω
    ⦃fun ((p, d, s, _ω, o), _) => VelocityInv p d o s⦄ := by
  constructor
  intro hpre
  exact velocity_phase V ε r hV v p d o s ω hpre.1 hpre.2.1 hpre.2.2

noncomputable def dynamicWindowPS_velocity' (V Ω ε : ℝ) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) : SetM Result
    requires VelocityInv p d o s
    ensures res => VelocityInv res.robot.pos res.robot.dir res.posObs res.robot.speed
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
    ((p, d, s, ω, o), _) ← velocityDyn V ε r v p d o s ω
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v }

theorem dwps_velocity_eq (V Ω ε : ℝ) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) :
    dynamicWindowPS_velocity V Ω ε ⟨p, d, s, ω⟩ o v r = dynamicWindowPS_velocity' V Ω ε hV p d o v s ω r := by rfl

/-- Archive "Corollary 1.1: Velocity-controlled passive safety". -/
theorem dynamicWindowPS_velocity_safe_sq :
    ∀ V Ω ε p d o v s ω r,
      (0 ≤ V ∧ 0 < ε) → InitialSq p d o s →
        ∀ res ∈ SetM.run (dynamicWindowPS_velocity V Ω ε ⟨p, d, s, ω⟩ o v r),
          PassiveSafeSq res.robot.pos res.posObs res.robot.speed := by
  intro V Ω ε p d o v s ω r hb hi res hrun
  have hinit : VelocityInv p d o s := by
    rcases hi with ⟨rfl, _, hd⟩
    exact ⟨le_rfl, hd, by simp [PassiveSafeSq]⟩
  exact ((dynamicWindowPS_velocity'.spec V Ω ε hb.1 p d o v s ω r).le_wp hinit res hrun).2.2

/-! ## Archive Corollary 2: Velocity-controlled passive orientation safety -/

noncomputable def velocityAngularResponse (ε γ r σ : ℝ) :
    (Vec2 × Vec2 × Vec2 × ℝ × ℝ × ℝ) × ℝ → ℝ :=
  fun ((_p, _d, _o, s, _ω, β), t) => γ * |r| - σ * r * β - (ε - t) * s

theorem velocityAngularResponse_hasPrime (ε γ r σ : ℝ) (v : Vec2) (D) :
    HasPrime (Evolvable.denotation (orientationODE 0 r v, timeODE)) D
      (velocityAngularResponse ε γ r σ)
      (fun ((_p, _d, _o, s, ω, _β), _t) => s - σ * r * ω) := by
  ode_deriv [velocityAngularResponse, orientationODE, timeODE]

theorem velocity_angular_signed (ε γ r σ : ℝ) (v : Vec2)
    (hr : r ≠ 0) (hσ : σ = 1 ∨ σ = -1) :
    (fun st => curveError r st = 0 ∧ 0 < velocityAngularResponse ε γ r σ st)
    [[evolve (orientationODE 0 r v, timeODE) (orientationDomain ε)]]
    (fun ((_p, _d, _o, _s, _ω, β), _t) => σ * r * β < γ * |r|) := by
  apply dC (cut := fun st => curveError r st = 0)
  · exact fun st h => orientation_curve 0 r ε v hr st h.1
  · intro st h res hrun
    have hend := dIgt (ode := (orientationODE 0 r v, timeODE))
      (domain := fun st => orientationDomain ε st ∧ curveError r st = 0)
      (pre := fun st => 0 < velocityAngularResponse ε γ r σ st)
      (velocityAngularResponse ε γ r σ)
      (fun ((_p, _d, _o, s, ω, _β), _t) => s - σ * r * ω)
      (velocityAngularResponse_hasPrime ε γ r σ v _)
      (fun _ h => h) ?_ st h.2 res hrun
    · rcases res with ⟨⟨p, d, o, s, ω, β⟩, t⟩
      have hdom := dW (ode := (orientationODE 0 r v, timeODE))
        (domain := fun st => orientationDomain ε st ∧ curveError r st = 0)
        (pre := fun _ => True) (fun _ h => h) st trivial ((p, d, o, s, ω, β), t) hrun
      have hreserve := mul_nonneg (sub_nonneg.mpr hdom.1.1) hdom.1.2
      dsimp [velocityAngularResponse] at hend ⊢
      linarith
    · rintro ⟨⟨p, d, o, s, ω, β⟩, t⟩ ⟨hdom, hcurve⟩
      dsimp [curveError] at hcurve
      rcases hσ with rfl | rfl <;> dsimp <;> nlinarith [hdom.2]

@[reducible] def VelocityOrientationInv (γ : ℝ) (p d o : Vec2)
    (s r β : ℝ) (visible : Bool) : Prop :=
  0 ≤ s ∧ UnitDirectionSq d ∧ r ≠ 0 ∧
    (0 < s → 0 < distanceSq p o ∨ (visible = false ∧ |β| < γ))

@[reducible] def VelocityOrientationReady (V ε γ : ℝ) (p d o : Vec2)
    (s r β : ℝ) (visible : Bool) : Prop :=
  UnitDirectionSq d ∧ r ≠ 0 ∧ (s = 0 ∨
    (β = 0 ∧ (visible = true → VelocitySafe V ε p o s) ∧ ε * s < γ * |r|))

theorem velocity_orientation_phase (V ε γ r : ℝ) (visible : Bool) (hV : 0 ≤ V)
    (v p d o : Vec2) (s ω β : ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2)
    (hcurve : ω * r = s) (hready : VelocityOrientationReady V ε γ p d o s r β visible) :
    ∀ res ∈ SetM.run (evolve (orientationODE 0 r v, timeODE) (orientationDomain ε)
      ((p, d, o, s, ω, β), 0)),
      let ((pr, dr, or_, sr, _ω, βr), _t) := res
      VelocityOrientationInv γ pr dr or_ sr r βr visible := by
  rintro ⟨⟨pr, dr, or_, sr, ωr, βr⟩, t⟩ hrun
  rcases hready with ⟨hd, hr, hready⟩
  have hproj := orientation_projection 0 r ε v p d o s ω β 0
    ((pr, dr, or_, sr, ωr, βr), t) hrun
  have hdom := dW (ode := (motionODE 0 r v, timeODE)) (domain := domain ε)
    (pre := fun _ => True) (fun _ h => h)
    ((p, d, s, ω, o), 0) trivial ((pr, dr, sr, ωr, or_), t) hproj
  have hdr := motion_unit_preserved 0 r ε v
    ((p, d, s, ω, o), 0) hd ((pr, dr, sr, ωr, or_), t) hproj
  apply And.intro hdom.2 (And.intro hdr (And.intro hr ?_))
  intro hpos
  rcases hready with rfl | ⟨rfl, hvis, hturn⟩
  · have hs := speed_upper 0 r ε 0 v le_rfl
      ((p, d, 0, ω, o), 0) le_rfl ((pr, dr, sr, ωr, or_), t) hproj
    exact False.elim (not_lt_of_ge hs hpos)
  · by_cases hvisible : visible = true
    · exact Or.inl ((velocity_phase V ε r hV v p d o s ω hv hd (.inr (hvis hvisible))
        ((pr, dr, sr, ωr, or_), t) hproj).2.2 hpos)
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
      exact Or.inr ⟨Bool.eq_false_of_not_eq_true hvisible, hβ⟩

noncomputable def instantOrientationControl (V ε γ : ℝ) (p _d o : Vec2)
    (s ω r β : ℝ) (visible : Bool) :=
  velocityOrientationControl V ε γ p o s ω r β visible

@[spec] theorem instantOrientationControl_spec (V ε γ : ℝ) (p d o : Vec2)
    (s ω r β : ℝ) (visible : Bool) :
    ⦃UnitDirectionSq d ∧ r ≠ 0⦄ instantOrientationControl V ε γ p d o s ω r β visible
    ⦃fun (s, _ω, r, o, β, visible) => VelocityOrientationReady V ε γ p d o s r β visible⦄ := by
  unfold instantOrientationControl velocityOrientationControl
  vcgen
  all_goals simp_all (config := { zetaDelta := true })

noncomputable def velocityOrientationStep (_V ε _γ r : ℝ) (_visible : Bool)
    (v p d o : Vec2) (s ω β : ℝ) :=
  evolve (orientationODE 0 r v, timeODE) (orientationDomain ε) ((p, d, o, s, ω, β), 0)

@[spec] theorem velocityOrientationStep_spec (V ε γ r : ℝ) (visible : Bool) (hV : 0 ≤ V)
    (v p d o : Vec2) (s ω β : ℝ) :
    ⦃v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 ∧ ω * r = s ∧
      VelocityOrientationReady V ε γ p d o s r β visible⦄
    velocityOrientationStep V ε γ r visible v p d o s ω β
    ⦃fun ((p, d, o, s, _ω, β), _t) => VelocityOrientationInv γ p d o s r β visible⦄ := by
  exact ⟨fun h => velocity_orientation_phase V ε γ r visible hV
    v p d o s ω β h.1 h.2.1 h.2.2⟩

noncomputable def dynamicWindowPOS_velocity' (V ε γ : ℝ) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r β : ℝ) (visible : Bool) :
    SetM OrientationResult
    requires VelocityOrientationInv γ p d o s r β visible
    ensures res =>
      VelocityOrientationInv γ res.robot.pos res.robot.dir res.posObs res.robot.speed res.r res.β res.visible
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
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v, β, visible }

theorem dwpos_velocity_eq (V ε γ : ℝ) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r β : ℝ) (visible : Bool) :
    dynamicWindowPOS_velocity V ε γ ⟨p, d, s, ω⟩ o v r β visible =
      dynamicWindowPOS_velocity' V ε γ hV p d o v s ω r β visible := by rfl

/-- Archive "Corollary 2: Velocity-controlled passive orientation safety". -/
theorem dynamicWindowPOS_velocity_safe_sq :
    ∀ V ε γ p d o v s ω r β visible,
      (0 ≤ V ∧ 0 < ε ∧ 0 < γ) → (InitialSq p d o s ∧ β = 0 ∧ r ≠ 0) →
        ∀ res ∈ SetM.run (dynamicWindowPOS_velocity V ε γ ⟨p, d, s, ω⟩ o v r β visible),
          0 < res.robot.speed → 0 < distanceSq res.robot.pos res.posObs ∨
            (res.visible = false ∧ |res.β| < γ) := by
  intro V ε γ p d o v s ω r β visible hb hi res hrun
  have hinit : VelocityOrientationInv γ p d o s r β visible := by
    rcases hi with ⟨⟨rfl, _, hd⟩, _, hr⟩
    exact ⟨le_rfl, hd, hr, by simp⟩
  exact ((dynamicWindowPOS_velocity'.spec V ε γ hb.1 p d o v s ω r β visible).le_wp
    hinit res hrun).2.2.2


/-! ## The challenge statements

The challenge states the corollaries with the journal's norms; `IJRR17.Direct.Proof` translates. -/

@[reducible]
def ImperfectInitial (Δd : ℝ) (robot : Robot) (posObs : Vec2) : Prop :=
  robot.speed = 0 ∧ 0 < ‖robot.pos - posObs‖ ∧ ApproxDirection Δd robot.dir

theorem imperfectInitial_sq {Δd : ℝ} {robot : Robot} {o : Vec2}
    (h : ImperfectInitial Δd robot o) :
    ImperfectInitialSq Δd robot.pos robot.dir o robot.speed :=
  ⟨h.1, (norm_sub_pos_iff _ o).mp h.2.1, h.2.2⟩

theorem dynamicWindowSS_imperfect_safe :
    ∀ A b Ω ε Δd robot posObs r,
      Bounds A b 0 ε → (0 ≤ Δd ∧ Δd ≤ 1) → ImperfectInitial Δd robot posObs →
        ∀ res ∈ SetM.run (dynamicWindowSS_imperfect A b Ω ε Δd robot posObs r),
          0 < ‖res.robot.pos - res.posObs‖ := by
  intro A b Ω ε Δd ⟨p, d, s, ω⟩ o r hB hΔ hI res hres
  exact (norm_sub_pos_iff _ _).mpr
    (dynamicWindowSS_imperfect_safe_sq A b Ω ε Δd p d o s ω r hB hΔ (imperfectInitial_sq hI)
      res hres)

theorem dynamicWindowSS_imperfectNoDiv_safe :
    ∀ A b Ω ε Δd robot posObs r,
      Bounds A b 0 ε → (0 ≤ Δd ∧ Δd ≤ 1) →
      (ImperfectInitial Δd robot posObs ∧ robot.ω = 0 ∧ r = 1) →
        ∀ res ∈ SetM.run (dynamicWindowSS_imperfectNoDiv A b Ω ε Δd robot posObs r),
          0 < ‖res.robot.pos - res.posObs‖ := by
  intro A b Ω ε Δd ⟨p, d, s, ω⟩ o r hB hΔ hI res hres
  exact (norm_sub_pos_iff _ _).mpr (dynamicWindowSS_imperfectNoDiv_safe_sq A b Ω ε Δd p d o s ω r
    hB hΔ ⟨imperfectInitial_sq hI.1, hI.2⟩ res hres)

theorem dynamicWindowPS_velocity_safe :
    ∀ Vobs Ω ε robot posObs vObs r,
      (0 ≤ Vobs ∧ 0 < ε) → Initial robot posObs →
        ∀ res ∈ SetM.run (dynamicWindowPS_velocity Vobs Ω ε robot posObs vObs r),
          PassiveSafe res.robot res.posObs := by
  intro V Ω ε ⟨p, d, s, ω⟩ o v r hB hI res hres
  exact passiveSafe_of_sq
    (dynamicWindowPS_velocity_safe_sq V Ω ε p d o v s ω r hB (initial_sq hI) res hres)

theorem dynamicWindowPOS_velocity_safe :
    ∀ Vobs ε γ robot posObs vObs r β visible,
      (0 ≤ Vobs ∧ 0 < ε ∧ 0 < γ) → (Initial robot posObs ∧ β = 0 ∧ r ≠ 0) →
        ∀ res ∈ SetM.run (dynamicWindowPOS_velocity Vobs ε γ robot posObs vObs r β visible),
          0 < res.robot.speed → 0 < ‖res.robot.pos - res.posObs‖ ∨
            (res.visible = false ∧ |res.β| < γ) := by
  intro V ε γ ⟨p, d, s, ω⟩ o v r β vis hB hI res hres hs
  exact (dynamicWindowPOS_velocity_safe_sq V ε γ p d o v s ω r β vis hB ⟨initial_sq hI.1, hI.2⟩
    res hres hs).imp_left (norm_sub_pos_iff _ _).mpr

end IJRR17.Direct
