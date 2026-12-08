import CPSLib.Examples.IJRR17.Direct.Model
import CPSLib.Examples.IJRR17.Lemmas
import CPSLib.Tactic.OdeDeriv
import CPSLib.Stdlib.Helpers

/-!
# Ground-Robot Obstacle Avoidance and Navigation (IJRR17): proofs of the programs

Independent proofs of journal Theorems 1--12, with the corrected statement for Theorem 10. The
archive corollaries are proved in `Extra/Proof.lean`. The counterexample to the printed Theorem 10
is in `Extra/Counterexample.lean`. No admitted challenge theorem is imported.

The challenge states safety with the paper's norms (`‖p - o‖`, `‖d‖ = 1`, `‖v‖ ≤ V`). The proofs
below work with the archive's polynomial forms instead (`distanceSq`, `UnitDirectionSq`, and the
other `…Sq` predicates), and the section "The challenge statements" at the end translates. The
facts that do not mention a program are in `CPSLib.Examples.IJRR17.Lemmas`, shared with
`Structured/Proof.lean`: the runs of the refined obstacle of Model 5, and the archive's
stopping-distance, friendly-margin, orientation, remaining-reaction-time, waypoint and
intersection invariants of the flows.

Intrinsic contracts and `vcgen` compose the controllers and loops with these invariants. The
diamond claims use explicit trajectories and successful finite runs: braking of `obstacleProg`,
waypoint acceleration and coasting, and waiting before crossing an intersection.
-/

noncomputable section

open CPSLib
open Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true

namespace IJRR17.Direct

/-! ## The archive's polynomial forms -/

/-- `Initial` in polynomial form. -/
@[reducible]
def InitialSq (p d o : Vec2) (s : ℝ) : Prop :=
  s = 0 ∧ 0 < distanceSq p o ∧ UnitDirectionSq d

/-- `FriendlyInitial` in polynomial form. -/
@[reducible]
def FriendlyInitialSq (bo τ V : ℝ) (p d o v : Vec2) (s : ℝ) : Prop :=
  s = 0 ∧ friendlyMargin bo τ V < infNorm (p - o) ∧
    v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 ∧ UnitDirectionSq d

/-- `PassiveFriendlySafe` in polynomial form, as archive Theorem 3 states it. -/
@[reducible]
def PassiveFriendlySafeSq (bo τ V ε : ℝ) (p o v : Vec2) (s : ℝ) : Prop :=
  (0 < s → friendlyMargin bo τ V ^ 2 < distanceSq p o) ∧
  (∀ (so : ℝ) (do_ : Vec2),
    (0 ≤ so ∧ so ^ 2 = v 0 ^ 2 + v 1 ^ 2 ∧ so • do_ = v ∧
      friendlyMargin bo τ V ^ 2 < distanceSq p o) →
      ∃ res ∈ SetM.run (obstacleProg bo V ε do_ o so), 0 < distanceSq p res.1 ∧ res.2 = 0)

@[reducible]
def StaticReady (A b ε : ℝ) (p d o : Vec2) (s a : ℝ) : Prop :=
  (a = -b ∧ StaticInv b p d o s) ∨
  (s = 0 ∧ a = 0 ∧ StaticInv b p d o s) ∨
  (a = A ∧ 0 ≤ s ∧ UnitDirectionSq d ∧ ClearanceGuard A b 0 ε p o s)

theorem static_initial (b : ℝ) (p d o : Vec2) (s : ℝ) :
    InitialSq p d o s → StaticInv b p d o s := by
  rintro ⟨rfl, hsep, hd⟩
  apply And.intro le_rfl (And.intro hd ?_)
  simp only [stopDist, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
  by_contra h
  have hmax := le_of_not_gt h
  have hzero := (max_le_iff.mp hmax)
  dsimp [infNorm] at hzero
  have hx := abs_nonpos_iff.mp hzero.1
  have hy := abs_nonpos_iff.mp hzero.2
  simp [distanceSq, hx, hy] at hsep

def dyn (ε a r : ℝ) (v p d o : Vec2) (s ω : ℝ) :=
  evolve (motionODE a r v, timeODE) (domain ε) ((p, d, s, ω, o), 0)

noncomputable def staticControl (A b Ω ε : ℝ) (p _d o : Vec2) (s sMeasured ω r : ℝ) :=
  ctrl_robot b Ω (pure A) (fun p o s _ => ClearanceGuard A b 0 ε p o s) p o s sMeasured ω r

noncomputable def staticDyn (_A _b ε a r : ℝ) (v p d o : Vec2) (s ω : ℝ) :=
  dyn ε a r v p d o s ω

@[spec] theorem ctrl_r_static_spec (A b Ω ε : ℝ) (p d o : Vec2) (s sMeasured ω r : ℝ) :
    ⦃sMeasured = s ∧ StaticInv b p d o s⦄
      staticControl A b Ω ε p d o s sMeasured ω r
    ⦃fun (a, _ω, _r, o) => StaticReady A b ε p d o s a⦄ := by
  unfold staticControl ctrl_robot
  vcgen
  all_goals simp_all (config := { zetaDelta := true })

@[spec] theorem dyn_static_spec (A b ε a r : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (v p d o : Vec2) (s ω : ℝ) :
    ⦃v = 0 ∧ StaticReady A b ε p d o s a⦄ staticDyn A b ε a r v p d o s ω
    ⦃fun ((p, d, s, _ω, o), _) => StaticInv b p d o s⦄ := by
  constructor
  intro hpre
  rcases hpre with ⟨rfl, hready⟩
  rcases hready with ⟨rfl, hs, hd, hclear⟩ | ⟨rfl, rfl, hs, hd, hclear⟩ |
    ⟨rfl, hs, hd, hsafe⟩
  · exact response_clearance b ε (-b) r hb (.inl rfl) p d o s ω hd
      (by simpa [ClearanceGuard, stoppingMargin, hb.ne'] using hclear)
  · exact response_clearance b ε 0 r hb (.inr le_rfl) p d o 0 ω hd
      (by simpa [ClearanceGuard, stoppingMargin, stopDist] using hclear)
  · exact response_clearance b ε a r hb (.inr hA) p d o s ω hd hsafe

noncomputable def dynamicWindowSS' (A b Ω ε : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (p d o : Vec2) (s ω r : ℝ) : SetM Result
    requires StaticInv b p d o s
    ensures res => StaticInv b res.robot.pos res.robot.dir res.posObs res.robot.speed
    := do
  let mut (p, d, o, s, ω, r, v, a) := (p, d, o, s, ω, r, (0 : Vec2), 0)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => StaticInv b p d o s do
    let (pMeasured, sMeasured) ← pure (p, s)
    v ← pure 0
    (a, ω, r, o) ← staticControl A b Ω ε pMeasured d o s sMeasured ω r
    let aActual ← pure a
    ((p, d, s, ω, o), _) ← staticDyn A b ε aActual r v p d o s ω
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v }

theorem dwss_eq (A b Ω ε : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (p d o : Vec2) (s ω r : ℝ) :
    dynamicWindowSS A b Ω ε ⟨p, d, s, ω⟩ o r = dynamicWindowSS' A b Ω ε hA hb p d o s ω r := by
  rfl

/-- Journal Theorem 1 / archive "Theorem 1: Static safety". -/
theorem dynamicWindowSS_safe_sq :
    ∀ A b Ω ε p d o s ω r,
      Bounds A b 0 ε → InitialSq p d o s →
        ∀ res ∈ SetM.run (dynamicWindowSS A b Ω ε ⟨p, d, s, ω⟩ o r),
          0 < distanceSq res.robot.pos res.posObs := by
  intro A b Ω ε p d o s ω r hbounds hinit res hrun
  rw [dwss_eq A b Ω ε hbounds.1 hbounds.2.1] at hrun
  exact static_separated b hbounds.2.1 _ _ _ _
    ((dynamicWindowSS'.spec A b Ω ε hbounds.1 hbounds.2.1 p d o s ω r).le_wp
      (static_initial b p d o s hinit) res hrun)

@[reducible]
def PassiveReady (A b V ε : ℝ) (p d o : Vec2) (s a : ℝ) : Prop :=
  (a ≤ -b ∧ PassiveInv b V p d o s) ∨
  (s = 0 ∧ a = 0 ∧ UnitDirectionSq d) ∨
  (0 ≤ a ∧ a ≤ A ∧ UnitDirectionSq d ∧ ClearanceGuard A b V ε p o s)

noncomputable def passiveControl (A b V Ω ε : ℝ) (p _d o : Vec2)
    (s sMeasured ω r : ℝ) :=
  ctrl_robot b Ω (pure A) (fun p o s _ => ClearanceGuard A b V ε p o s) p o s sMeasured ω r

noncomputable def passiveDyn (_A _b _V ε a r : ℝ) (v p d o : Vec2) (s ω : ℝ) :=
  dyn ε a r v p d o s ω

@[spec] theorem ctrl_o_spec (V : ℝ) :
    ⦃True⦄ ctrl_obs V ⦃fun v => v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2⦄ := by
  unfold ctrl_obs
  vcgen
  rename_i v hv
  change ‖v‖ ≤ V at hv
  simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using
    (sq_le_sq₀ (norm_nonneg v) ((norm_nonneg v).trans hv)).mpr hv

@[spec] theorem passiveControl_spec (A b V Ω ε : ℝ) (hA : 0 ≤ A)
    (p d o : Vec2) (s sMeasured ω r : ℝ) :
    ⦃sMeasured = s ∧ PassiveInv b V p d o s⦄
      passiveControl A b V Ω ε p d o s sMeasured ω r
    ⦃fun (a, _ω, _r, o) => PassiveReady A b V ε p d o s a⦄ := by
  unfold passiveControl ctrl_robot
  vcgen
  all_goals simp_all (config := { zetaDelta := true })

@[spec] theorem passiveDyn_spec (A b V ε a r : ℝ) (hA : 0 ≤ A)
    (hb : 0 < b) (hV : 0 ≤ V) (v p d o : Vec2) (s ω : ℝ) :
    ⦃v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 ∧ PassiveReady A b V ε p d o s a⦄
      passiveDyn A b V ε a r v p d o s ω
    ⦃fun ((p, d, s, _ω, o), _) => PassiveInv b V p d o s⦄ := by
  constructor
  intro hpre
  rcases hpre with ⟨hv, hready⟩
  rcases hready with ⟨ha, hs, hd, hclear⟩ | ⟨rfl, rfl, hd⟩ | ⟨ha, haA, hd, hsafe⟩
  · by_cases hpos : 0 < s
    · exact passive_response_clearance (-b) b V ε a r hb hV (.inl rfl) ha v p d o s ω hv hd
        (by simpa [ClearanceGuard, stoppingMargin, hb.ne'] using hclear hpos)
    · exact stopped_passive b V ε a r v (by linarith)
        ((p, d, s, ω, o), 0) ⟨le_antisymm (le_of_not_gt hpos) hs, hd⟩
  · exact stopped_passive b V ε 0 r v le_rfl ((p, d, 0, ω, o), 0) ⟨rfl, hd⟩
  · exact passive_response_clearance A b V ε a r hb hV (.inr hA) haA v p d o s ω hv hd hsafe

theorem passive_initial (b V : ℝ) (p d o : Vec2) (s : ℝ) :
    InitialSq p d o s → PassiveInv b V p d o s := by
  rintro ⟨rfl, _hsep, hd⟩
  exact ⟨le_rfl, hd, fun h => False.elim (lt_irrefl 0 h)⟩

noncomputable def dynamicWindowPS' (A b V Ω ε : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) : SetM Result
    requires PassiveInv b V p d o s
    ensures res => PassiveInv b V res.robot.pos res.robot.dir res.posObs res.robot.speed
    := do
  let mut (p, d, o, s, ω, r, v, a) := (p, d, o, s, ω, r, v, 0)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => PassiveInv b V p d o s do
    let (pMeasured, sMeasured) ← pure (p, s)
    v ← ctrl_obs V
    (a, ω, r, o) ← passiveControl A b V Ω ε pMeasured d o s sMeasured ω r
    let aActual ← pure a
    ((p, d, s, ω, o), _) ← passiveDyn A b V ε aActual r v p d o s ω
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v }

theorem dwps_eq (A b V Ω ε : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) :
    dynamicWindowPS A b V Ω ε ⟨p, d, s, ω⟩ o v r = dynamicWindowPS' A b V Ω ε hA hb hV p d o v s ω r := by
  rfl

/-- Journal Theorem 2 / archive "Theorem 2: Passive safety". -/
theorem dynamicWindowPS_safe_sq :
    ∀ A b V Ω ε p d o v s ω r,
      Bounds A b V ε → InitialSq p d o s →
        ∀ res ∈ SetM.run (dynamicWindowPS A b V Ω ε ⟨p, d, s, ω⟩ o v r),
          PassiveSafeSq res.robot.pos res.posObs res.robot.speed := by
  intro A b V Ω ε p d o v s ω r hbounds hinit res hrun
  rw [dwps_eq A b V Ω ε hbounds.1 hbounds.2.1 hbounds.2.2.1] at hrun
  exact passive_separated b V hbounds.2.1 hbounds.2.2.1 _ _ _ _
    ((dynamicWindowPS'.spec A b V Ω ε hbounds.1 hbounds.2.1 hbounds.2.2.1 p d o v s ω r).le_wp
      (passive_initial b V p d o s hinit) res hrun)

noncomputable def locationControl (A b V Ω ε Δp : ℝ) (_p pm _d o : Vec2)
    (s sm ω r : ℝ) :=
  ctrl_robot b Ω (pure A)
    (fun p o s _ => stoppingMargin A b V ε s + Δp < infNorm (p - o)) pm o s sm ω r

@[spec] theorem locate_spec (Δp : ℝ) (p : Vec2) (s : ℝ) :
    ⦃True⦄ locate Δp p s ⦃fun (pm, sm) => distanceSq pm p ≤ Δp ^ 2 ∧ sm = s⦄ := by
  unfold locate
  vcgen
  rename_i hpm
  change ‖_ - p‖ ≤ Δp at hpm
  simpa [distanceSq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hpm)).mpr hpm

@[spec] theorem locationControl_spec (A b V Ω ε Δp : ℝ) (hA : 0 ≤ A) (hΔ : 0 ≤ Δp)
    (p pm d o : Vec2) (s sm ω r : ℝ) :
    ⦃distanceSq pm p ≤ Δp ^ 2 ∧ sm = s ∧ PassiveInv b V p d o s⦄
      locationControl A b V Ω ε Δp p pm d o s sm ω r
    ⦃fun (a, _ω, _r, o) => PassiveReady A b V ε p d o s a⦄ := by
  unfold locationControl ctrl_robot
  vcgen
  case vc1 => simp_all (config := { zetaDelta := true })
  case vc2 => simp_all (config := { zetaDelta := true })
  case vc3 =>
    rename_i hpre _ _ hguard
    exact Or.inr (Or.inr ⟨hA, le_rfl, hpre.2.2.2.1,
      location_safe A b V ε Δp p pm _ s hΔ hpre.1
        (by simpa [hpre.2.1] using hguard)⟩)

noncomputable def dynamicWindowPSLU' (A b V Ω ε Δp : ℝ) (hΔ : 0 ≤ Δp) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) : SetM Result
    requires PassiveInv b V p d o s
    ensures res => PassiveInv b V res.robot.pos res.robot.dir res.posObs res.robot.speed
    := do
  let mut (p, d, o, s, ω, r, v, a) := (p, d, o, s, ω, r, v, 0)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => PassiveInv b V p d o s do
    let (pMeasured, sMeasured) ← locate Δp p s
    v ← ctrl_obs V
    (a, ω, r, o) ← locationControl A b V Ω ε Δp p pMeasured d o s sMeasured ω r
    let aActual ← pure a
    ((p, d, s, ω, o), _) ← passiveDyn A b V ε aActual r v p d o s ω
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v }

theorem dwpslu_eq (A b V Ω ε Δp : ℝ) (hΔ : 0 ≤ Δp) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) :
    dynamicWindowPSLU A b V Ω ε Δp ⟨p, d, s, ω⟩ o v r = dynamicWindowPSLU' A b V Ω ε Δp hΔ hA hb hV p d o v s ω r := by
  rfl

theorem dynamicWindowPSLU_safe_sq :
    ∀ A b V Ω ε Δp p d o v s ω r,
      Bounds A b V ε → 0 ≤ Δp → InitialSq p d o s →
        ∀ res ∈ SetM.run (dynamicWindowPSLU A b V Ω ε Δp ⟨p, d, s, ω⟩ o v r),
          PassiveSafeSq res.robot.pos res.posObs res.robot.speed := by
  intro A b V Ω ε Δp p d o v s ω r hbounds hΔ hinit res hrun
  rw [dwpslu_eq A b V Ω ε Δp hΔ hbounds.1 hbounds.2.1 hbounds.2.2.1] at hrun
  exact passive_separated b V hbounds.2.1 hbounds.2.2.1 _ _ _ _
    ((dynamicWindowPSLU'.spec A b V Ω ε Δp hΔ hbounds.1 hbounds.2.1 hbounds.2.2.1 p d o v s ω r).le_wp
      (passive_initial b V p d o s hinit) res hrun)

@[spec] theorem sense_spec (Δs : ℝ) (p : Vec2) (s : ℝ) :
    ⦃True⦄ sense Δs p s ⦃fun (pm, sm) => pm = p ∧ s ≤ sm⦄ := by
  unfold sense
  vcgen
  rename_i hsm
  change 0 ≤ speedMeasured ∧ s - Δs ≤ speedMeasured ∧ speedMeasured ≤ s + Δs at hsm
  linarith [hsm.2.1]

noncomputable def velocityControl (A b V Ω ε : ℝ) (p _d o : Vec2)
    (s sm ω r : ℝ) :=
  ctrl_robot b Ω (pure A) (fun p o s _ => ClearanceGuard A b V ε p o s) p o s sm ω r

@[spec] theorem velocityControl_spec (A b V Ω ε : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (hV : 0 ≤ V) (hε : 0 ≤ ε) (p d o : Vec2) (s sm ω r : ℝ) :
    ⦃s ≤ sm ∧ PassiveInv b V p d o s⦄
      velocityControl A b V Ω ε p d o s sm ω r
    ⦃fun (a, _ω, _r, o) => PassiveReady A b V ε p d o s a⦄ := by
  unfold velocityControl ctrl_robot
  vcgen
  case vc1 => simp_all (config := { zetaDelta := true })
  case vc2 => simp_all (config := { zetaDelta := true })
  case vc3 =>
    rename_i hpre _ _ hguard
    exact Or.inr (Or.inr ⟨hA, le_rfl, hpre.2.2.1,
      (stoppingMargin_speed_mono A b V ε s sm hA hb hV hε hpre.2.1 hpre.1).trans_lt hguard⟩)

noncomputable def dynamicWindowPSVU' (A b V Ω ε Δs : ℝ) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) : SetM Result
    requires PassiveInv b V p d o s
    ensures res => PassiveInv b V res.robot.pos res.robot.dir res.posObs res.robot.speed
    := do
  let mut (p, d, o, s, ω, r, v, a) := (p, d, o, s, ω, r, v, 0)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => PassiveInv b V p d o s do
    let (pMeasured, sMeasured) ← sense Δs p s
    v ← ctrl_obs V
    (a, ω, r, o) ← velocityControl A b V Ω ε pMeasured d o s sMeasured ω r
    let aActual ← pure a
    ((p, d, s, ω, o), _) ← passiveDyn A b V ε aActual r v p d o s ω
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v }

theorem dwpsvu_eq (A b V Ω ε Δs : ℝ) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) :
    dynamicWindowPSVU A b V Ω ε Δs ⟨p, d, s, ω⟩ o v r = dynamicWindowPSVU' A b V Ω ε Δs hε hA hb hV p d o v s ω r := by
  rfl

theorem dynamicWindowPSVU_safe_sq :
    ∀ A b V Ω ε Δs p d o v s ω r,
      Bounds A b V ε → 0 ≤ Δs → InitialSq p d o s →
        ∀ res ∈ SetM.run (dynamicWindowPSVU A b V Ω ε Δs ⟨p, d, s, ω⟩ o v r),
          PassiveSafeSq res.robot.pos res.posObs res.robot.speed := by
  intro A b V Ω ε Δs p d o v s ω r hbounds _hΔ hinit res hrun
  rw [dwpsvu_eq A b V Ω ε Δs hbounds.2.2.2.le hbounds.1 hbounds.2.1 hbounds.2.2.1] at hrun
  exact passive_separated b V hbounds.2.1 hbounds.2.2.1 _ _ _ _
    ((dynamicWindowPSVU'.spec A b V Ω ε Δs hbounds.2.2.2.le hbounds.1 hbounds.2.1 hbounds.2.2.1
      p d o v s ω r).le_wp (passive_initial b V p d o s hinit) res hrun)

@[reducible]
def PerturbReady (A b V ε Δa : ℝ) (p d o : Vec2) (s a : ℝ) : Prop :=
  (a = -b ∧ PassiveInv (b * Δa) V p d o s) ∨
  (s = 0 ∧ a = 0 ∧ UnitDirectionSq d) ∨
  (a = A ∧ UnitDirectionSq d ∧ ClearanceGuard A (b * Δa) V ε p o s)

noncomputable def perturbControl (A b V Ω ε Δa : ℝ) (p _d o : Vec2)
    (s sm ω r : ℝ) :=
  ctrl_robot b Ω (pure A) (fun p o s _ => ClearanceGuard A (b * Δa) V ε p o s) p o s sm ω r

noncomputable def perturbAct (_A _b _V _ε Δa : ℝ) (_p _d _o : Vec2) (_s a : ℝ) :=
  actuate Δa a

@[spec] theorem perturbControl_spec (A b V Ω ε Δa : ℝ) (p d o : Vec2) (s sm ω r : ℝ) :
    ⦃sm = s ∧ PassiveInv (b * Δa) V p d o s⦄
      perturbControl A b V Ω ε Δa p d o s sm ω r
    ⦃fun (a, _ω, _r, o) => PerturbReady A b V ε Δa p d o s a⦄ := by
  unfold perturbControl ctrl_robot
  vcgen
  all_goals simp_all (config := { zetaDelta := true })

@[spec] theorem perturbAct_spec (A b V ε Δa : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (hΔ : 0 < Δa) (p d o : Vec2) (s a : ℝ) :
    ⦃PerturbReady A b V ε Δa p d o s a⦄ perturbAct A b V ε Δa p d o s a
    ⦃fun actual => PassiveReady A (b * Δa) V ε p d o s actual⦄ := by
  unfold perturbAct actuate
  vcgen
  rename_i hpre hδ
  change 0 < Δa ∧ Δa ≤ _ ∧ _ ≤ 1 at hδ
  rcases hpre with ⟨rfl, hinv⟩ | ⟨rfl, rfl, hd⟩ | ⟨rfl, hd, hsafe⟩
  · exact Or.inl ⟨by nlinarith [hδ.2.1], hinv⟩
  · exact Or.inr (Or.inl ⟨rfl, mul_zero _, hd⟩)
  · exact Or.inr (Or.inr ⟨mul_nonneg (by linarith [hδ.2.1]) hA,
      by nlinarith [hδ.2.2], hd, hsafe⟩)

noncomputable def dynamicWindowPSAP' (A b V Ω ε Δa : ℝ) (hΔ : 0 < Δa) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) : SetM Result
    requires PassiveInv (b * Δa) V p d o s
    ensures res => PassiveInv (b * Δa) V res.robot.pos res.robot.dir res.posObs res.robot.speed
    := do
  let mut (p, d, o, s, ω, r, v, a) := (p, d, o, s, ω, r, v, 0)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => PassiveInv (b * Δa) V p d o s do
    let (pMeasured, sMeasured) ← pure (p, s)
    v ← ctrl_obs V
    (a, ω, r, o) ← perturbControl A b V Ω ε Δa pMeasured d o s sMeasured ω r
    let aActual ← perturbAct A b V ε Δa p d o s a
    ((p, d, s, ω, o), _) ← passiveDyn A (b * Δa) V ε aActual r v p d o s ω
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v }
where finally
  | spec => all_goals positivity

theorem dwpsap_eq (A b V Ω ε Δa : ℝ) (hΔ : 0 < Δa) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) :
    dynamicWindowPSAP A b V Ω ε Δa ⟨p, d, s, ω⟩ o v r = dynamicWindowPSAP' A b V Ω ε Δa hΔ hA hb hV p d o v s ω r := by
  rfl

theorem dynamicWindowPSAP_safe_sq :
    ∀ A b V Ω ε Δa p d o v s ω r,
      Bounds A b V ε → 0 < Δa → Δa ≤ 1 → InitialSq p d o s →
        ∀ res ∈ SetM.run (dynamicWindowPSAP A b V Ω ε Δa ⟨p, d, s, ω⟩ o v r),
          PassiveSafeSq res.robot.pos res.posObs res.robot.speed := by
  intro A b V Ω ε Δa p d o v s ω r hbounds hΔ _hΔle hinit res hrun
  rw [dwpsap_eq A b V Ω ε Δa hΔ hbounds.1 hbounds.2.1 hbounds.2.2.1] at hrun
  exact passive_separated (b * Δa) V (mul_pos hbounds.2.1 hΔ) hbounds.2.2.1 _ _ _ _
    ((dynamicWindowPSAP'.spec A b V Ω ε Δa hΔ hbounds.1 hbounds.2.1 hbounds.2.2.1
      p d o v s ω r).le_wp (passive_initial (b * Δa) V p d o s hinit) res hrun)

@[reducible]
def ActualReady (b V ε : ℝ) (p d o : Vec2) (s a : ℝ) : Prop :=
  (a = -b ∧ PassiveInv b V p d o s) ∨
  (s = 0 ∧ a = 0 ∧ UnitDirectionSq d) ∨
  (-b ≤ a ∧ 0 ≤ s ∧ UnitDirectionSq d ∧ actualMargin b V ε s a < infNorm (p - o))

@[spec] theorem driveActual_spec (A b : ℝ) :
    ⦃True⦄ driveActual A b ⦃fun a => -b ≤ a ∧ a ≤ A⦄ := by
  unfold driveActual
  vcgen
  all_goals
    rename_i h
    obtain ⟨_, _⟩ := h
    assumption

noncomputable def actualControl (A b V Ω ε : ℝ) (p _d o : Vec2) (s sm ω r : ℝ) :=
  ctrl_robot b Ω (driveActual A b) (fun p o s a => actualMargin b V ε s a < infNorm (p - o))
    p o s sm ω r

noncomputable def actualDyn (_b _V ε a r : ℝ) (v p d o : Vec2) (s ω : ℝ) :=
  dyn ε a r v p d o s ω

@[spec] theorem actualControl_spec (A b V Ω ε : ℝ) (p d o : Vec2) (s sm ω r : ℝ) :
    ⦃sm = s ∧ PassiveInv b V p d o s⦄ actualControl A b V Ω ε p d o s sm ω r
    ⦃fun (a, _ω, _r, o) => ActualReady b V ε p d o s a⦄ := by
  unfold actualControl ctrl_robot
  vcgen
  all_goals simp_all (config := { zetaDelta := true })

@[spec] theorem actualDyn_spec (b V ε a r : ℝ) (hb : 0 < b) (hV : 0 ≤ V) (hε : 0 < ε)
    (v p d o : Vec2) (s ω : ℝ) :
    ⦃v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 ∧ ActualReady b V ε p d o s a⦄
      actualDyn b V ε a r v p d o s ω
    ⦃fun ((p, d, s, _ω, o), _) => PassiveInv b V p d o s⦄ := by
  constructor
  intro hpre
  rcases hpre with ⟨hv, hready⟩
  rcases hready with ⟨rfl, hs, hd, hclear⟩ | ⟨rfl, rfl, hd⟩ | ⟨ha, hs, hd, hsafe⟩
  · by_cases hpos : 0 < s
    · exact passive_response_clearance (-b) b V ε (-b) r hb hV (.inl rfl) le_rfl v p d o s ω hv hd
        (by simpa [ClearanceGuard, stoppingMargin, hb.ne'] using hclear hpos)
    · exact stopped_passive b V ε (-b) r v (by linarith)
        ((p, d, s, ω, o), 0) ⟨le_antisymm (le_of_not_gt hpos) hs, hd⟩
  · exact stopped_passive b V ε 0 r v le_rfl ((p, d, 0, ω, o), 0) ⟨rfl, hd⟩
  · exact actual_clearance b V ε a r hb hV hε ha v p d o s ω hs hv hd hsafe

noncomputable def dynamicWindowPSA' (A b V Ω ε : ℝ) (hε : 0 < ε) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) : SetM Result
    requires PassiveInv b V p d o s
    ensures res => PassiveInv b V res.robot.pos res.robot.dir res.posObs res.robot.speed
    := do
  let mut (p, d, o, s, ω, r, v, a) := (p, d, o, s, ω, r, v, 0)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => PassiveInv b V p d o s do
    let (pMeasured, sMeasured) ← pure (p, s)
    v ← ctrl_obs V
    (a, ω, r, o) ← actualControl A b V Ω ε pMeasured d o s sMeasured ω r
    let aActual ← pure a
    ((p, d, s, ω, o), _) ← actualDyn b V ε aActual r v p d o s ω
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v }

theorem dwpsa_eq (A b V Ω ε : ℝ) (hε : 0 < ε) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) :
    dynamicWindowPSA A b V Ω ε ⟨p, d, s, ω⟩ o v r = dynamicWindowPSA' A b V Ω ε hε hb hV p d o v s ω r := by
  rfl

theorem dynamicWindowPSA_safe_sq :
    ∀ A b V Ω ε p d o v s ω r,
      Bounds A b V ε → InitialSq p d o s →
        ∀ res ∈ SetM.run (dynamicWindowPSA A b V Ω ε ⟨p, d, s, ω⟩ o v r),
          PassiveSafeSq res.robot.pos res.posObs res.robot.speed := by
  intro A b V Ω ε p d o v s ω r hbounds hinit res hrun
  rw [dwpsa_eq A b V Ω ε hbounds.2.2.2 hbounds.2.1 hbounds.2.2.1] at hrun
  exact passive_separated b V hbounds.2.1 hbounds.2.2.1 _ _ _ _
    ((dynamicWindowPSA'.spec A b V Ω ε hbounds.2.2.2 hbounds.2.1 hbounds.2.2.1 p d o v s ω r).le_wp
      (passive_initial b V p d o s hinit) res hrun)

noncomputable def asyncControl (A b V Ω ε : ℝ) (p _d o : Vec2) (s ω r : ℝ) :=
  ctrl_robot b Ω (pure A) (fun p o s _ => ClearanceGuard A b V ε p o s) p o s s ω r

@[spec] theorem asyncControl_spec (A b V Ω ε : ℝ) (hε : 0 ≤ ε)
    (p d o : Vec2) (s ω r : ℝ) :
    ⦃PassiveInv b V p d o s⦄ asyncControl A b V Ω ε p d o s ω r
    ⦃fun (a, ω, _r, o) => ReactionInv A b V ε a p d o s ω 0⦄ := by
  unfold asyncControl ctrl_robot
  vcgen
  case vc1 => simp_all (config := { zetaDelta := true })
  case vc2 => simp_all (config := { zetaDelta := true })
  case vc3 =>
    rename_i hpre _ _ hguard
    obtain ⟨i, σ, hσ, hmargin⟩ := signed_witness _ _ hguard
    refine ⟨hpre.1, hpre.2.1, hε, Or.inr (Or.inr ⟨rfl, i, σ, hσ, ?_⟩)⟩
    dsimp [passiveResponse, stoppingMargin] at hmargin ⊢
    simp only [sub_zero] at hmargin ⊢
    linarith

noncomputable def reactionDyn (_A _b _V ε a r : ℝ) (v p d o : Vec2) (s ω t : ℝ) :=
  evolve (motionODE a r v, timeODE) (domain ε) ((p, d, s, ω, o), t)

@[spec] theorem reactionDyn_spec (A b V ε a r : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (v p d o : Vec2) (s ω t : ℝ) :
    ⦃v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 ∧ ReactionInv A b V ε a p d o s ω t⦄
      reactionDyn A b V ε a r v p d o s ω t
    ⦃fun ((p, d, s, ω, o), t) => ReactionInv A b V ε a p d o s ω t⦄ := by
  constructor
  rintro ⟨hv, hinv⟩
  exact reaction_preserved A b V ε a r hA hb hV v hv ((p, d, s, ω, o), t) hinv

noncomputable def dynamicWindowPSNS' (A b V Ω ε : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (hε : 0 ≤ ε) (p d o v : Vec2) (s ω r : ℝ) : SetM Result
    requires PassiveInv b V p d o s
    ensures res => PassiveInv b V res.robot.pos res.robot.dir res.posObs res.robot.speed
    := do
  let mut (p, d, o, s, ω, r, v, a) := (p, d, o, s, ω, r, v, 0)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => PassiveInv b V p d o s do
    (a, ω, r, o) ← asyncControl A b V Ω ε p d o s ω r
    let mut t : ℝ := 0
    let m ← choose ℕ
    for _ in [:m]
        invariant _pref _suff => ReactionInv A b V ε a p d o s ω t do
      v ← ctrl_obs V
      ((p, d, s, ω, o), t) ← reactionDyn A b V ε a r v p d o s ω t
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v }
where finally
  | spec =>
    all_goals apply reaction_passive A b V ε _ hA hb hV
    all_goals assumption

theorem dwpsns_eq (A b V Ω ε : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (hε : 0 ≤ ε) (p d o v : Vec2) (s ω r : ℝ) :
    dynamicWindowPSNS A b V Ω ε ⟨p, d, s, ω⟩ o v r = dynamicWindowPSNS' A b V Ω ε hA hb hV hε p d o v s ω r := by
  rfl

/-- Journal Theorem 9 / archive "Passive safety for asynchronous controllers". -/
theorem dynamicWindowPSNS_safe_sq :
    ∀ A b V Ω ε p d o v s ω r,
      Bounds A b V ε → InitialSq p d o s →
        ∀ res ∈ SetM.run (dynamicWindowPSNS A b V Ω ε ⟨p, d, s, ω⟩ o v r),
          PassiveSafeSq res.robot.pos res.posObs res.robot.speed := by
  intro A b V Ω ε p d o v s ω r hbounds hinit res hrun
  rw [dwpsns_eq A b V Ω ε hbounds.1 hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2.le] at hrun
  exact passive_separated b V hbounds.2.1 hbounds.2.2.1 _ _ _ _
    ((dynamicWindowPSNS'.spec A b V Ω ε hbounds.1 hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2.le
      p d o v s ω r).le_wp (passive_initial b V p d o s hinit) res hrun)

noncomputable def orientControl (A b V Ω ε γ : ℝ) (p _d o : Vec2) (s ω r β : ℝ) (visible : Bool) :=
  ctrl_orientation A b V Ω ε γ p o s ω r β visible

@[spec] theorem orientControl_spec (A b V Ω ε γ : ℝ) (hb : 0 < b) (p d o : Vec2) (s ω r β : ℝ) (visible : Bool) :
    ⦃OrientationInv b V γ p d o s r β visible ∧ (0 < s → ω * r = s)⦄
      orientControl A b V Ω ε γ p d o s ω r β visible
    ⦃fun (a, ω, r, o, β, visible) =>
      OrientationReady A b V ε γ p d o s a r β visible ∧
        (0 < a ∨ 0 < s → ω * r = s)⦄ := by
  unfold orientControl ctrl_orientation
  dsimp only
  vcgen
  all_goals simp_all (config := { zetaDelta := true }) [show ¬ b < 0 by linarith, SetM.run, mul_comm]

noncomputable def orientStep (_A _b _V ε _γ a r : ℝ) (_visible : Bool)
    (v p d o : Vec2) (s ω β : ℝ) :=
  evolve (orientationODE a r v, timeODE) (orientationDomain ε) ((p, d, o, s, ω, β), 0)

@[spec] theorem orientStep_spec (A b V ε γ a r : ℝ) (visible : Bool)
    (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V) (v p d o : Vec2) (s ω β : ℝ) :
    ⦃v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 ∧
      (OrientationReady A b V ε γ p d o s a r β visible ∧
        (0 < a ∨ 0 < s → ω * r = s))⦄
      orientStep A b V ε γ a r visible v p d o s ω β
    ⦃fun ((p, d, o, s, ω, β), _t) =>
      OrientationInv b V γ p d o s r β visible ∧ (0 < s → ω * r = s)⦄ := by
  constructor
  rintro ⟨hv, hready, hcurve⟩
  exact orientation_step A b V ε γ a r visible hA hb hV v p d o s ω β hv hcurve hready

noncomputable def dynamicWindowPOS' (A b V Ω ε γ : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r β : ℝ) (visible : Bool) :
    SetM OrientationResult
    requires OrientationInv b V γ p d o s r β visible ∧ (0 < s → ω * r = s)
    ensures res => OrientationInv b V γ res.robot.pos res.robot.dir res.posObs res.robot.speed res.r res.β res.visible ∧
      (0 < res.robot.speed → res.robot.ω * res.r = res.robot.speed)
    := do
  let mut (p, d, o, s, ω, r, v, β, visible, a) := (p, d, o, s, ω, r, v, β, visible, 0)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => OrientationInv b V γ p d o s r β visible ∧ (0 < s → ω * r = s) do
    v ← ctrl_obs V
    (a, ω, r, o, β, visible) ← orientControl A b V Ω ε γ p d o s ω r β visible
    ((p, d, o, s, ω, β), _) ← orientStep A b V ε γ a r visible v p d o s ω β
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v, β, visible }

theorem dwpos_eq (A b V Ω ε γ : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r β : ℝ) (visible : Bool) :
    dynamicWindowPOS A b V Ω ε γ ⟨p, d, s, ω⟩ o v r β visible =
      dynamicWindowPOS' A b V Ω ε γ hA hb hV p d o v s ω r β visible := by rfl

/-- Journal Theorem 4 / archive "Theorem 4: Passive orientation safety". -/
theorem dynamicWindowPOS_safe_sq :
    ∀ A b V Ω ε γ p d o v s ω r β visible,
      Bounds A b V ε → 0 < γ →
      (InitialSq p d o s ∧ β = 0 ∧ r ≠ 0) →
        ∀ res ∈ SetM.run (dynamicWindowPOS A b V Ω ε γ ⟨p, d, s, ω⟩ o v r β visible),
          0 < res.robot.speed → 0 < distanceSq res.robot.pos res.posObs ∨
            (res.visible = false ∧ |res.β| < γ) := by
  intro A b V Ω ε γ p d o v s ω r β visible hbounds _hγ hinit res hrun
  rw [dwpos_eq A b V Ω ε γ hbounds.1 hbounds.2.1 hbounds.2.2.1] at hrun
  apply orientation_safe b V γ hbounds.2.1 hbounds.2.2.1 _ _ _ _ _ _ _
  have hstart : OrientationInv b V γ p d o s r β visible ∧ (0 < s → ω * r = s) := by
    rcases hinit with ⟨⟨rfl, _, hd⟩, _, hr⟩
    exact ⟨⟨le_rfl, hd, hr, by simp⟩, by simp⟩
  exact ((dynamicWindowPOS'.spec A b V Ω ε γ hbounds.1 hbounds.2.1 hbounds.2.2.1
    p d o v s ω r β visible).le_wp hstart res hrun).1

@[reducible]
def FriendlyReady (A b V ε C : ℝ) (p d o : Vec2) (s a : ℝ) : Prop :=
  (a = -b ∧ FriendlyInv b V C p d o s) ∨
  (s = 0 ∧ a = 0 ∧ UnitDirectionSq d) ∨
  (a = A ∧ UnitDirectionSq d ∧ stoppingMargin A b V ε s + C < infNorm (p - o))

noncomputable def friendlyControl (A b V Ω ε C : ℝ) (p _d o : Vec2) (s sm ω r : ℝ) :=
  ctrl_robot b Ω (pure A) (fun p o s _ => stoppingMargin A b V ε s + C < infNorm (p - o)) p o s sm ω r

noncomputable def friendlyDyn (_A _b _V ε _C a r : ℝ) (v p d o : Vec2) (s ω : ℝ) :=
  dyn ε a r v p d o s ω

@[spec] theorem friendlyControl_spec (A b V Ω ε C : ℝ) (p d o : Vec2) (s sm ω r : ℝ) :
    ⦃sm = s ∧ FriendlyInv b V C p d o s⦄ friendlyControl A b V Ω ε C p d o s sm ω r
    ⦃fun (a, _ω, _r, o) => FriendlyReady A b V ε C p d o s a⦄ := by
  unfold friendlyControl ctrl_robot
  vcgen
  all_goals simp_all (config := { zetaDelta := true })

@[spec] theorem friendlyDyn_spec (A b V ε C a r : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (v p d o : Vec2) (s ω : ℝ) :
    ⦃v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 ∧ FriendlyReady A b V ε C p d o s a⦄
      friendlyDyn A b V ε C a r v p d o s ω
    ⦃fun ((p, d, s, _ω, o), _) => FriendlyInv b V C p d o s⦄ := by
  constructor
  intro hpre
  rcases hpre with ⟨hv, hready⟩
  rcases hready with ⟨rfl, hs, hd, hclear⟩ | ⟨rfl, rfl, hd⟩ | ⟨rfl, hd, hsafe⟩
  · by_cases hpos : 0 < s
    · exact friendly_clearance (-b) b V ε (-b) r C hb hV (.inl rfl) le_rfl v p d o s ω hv hd
        (by simpa [stoppingMargin, hb.ne'] using hclear hpos)
    · exact stopped_friendly b V C ε (-b) r v (by linarith)
        ((p, d, s, ω, o), 0) ⟨le_antisymm (le_of_not_gt hpos) hs, hd⟩
  · exact stopped_friendly b V C ε 0 r v le_rfl ((p, d, 0, ω, o), 0) ⟨rfl, hd⟩
  · exact friendly_clearance a b V ε a r C hb hV (.inr hA) le_rfl v p d o s ω hv hd hsafe

noncomputable def dynamicWindowPFS' (A b bo τ V Ω ε : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) : SetM Result
    requires FriendlyInv b V (friendlyMargin bo τ V) p d o s ∧ v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2
    ensures res =>
      FriendlyInv b V (friendlyMargin bo τ V) res.robot.pos res.robot.dir res.posObs res.robot.speed ∧
        res.vObs 0 ^ 2 + res.vObs 1 ^ 2 ≤ V ^ 2
    := do
  let mut (p, d, o, s, ω, r, v, a) := (p, d, o, s, ω, r, v, 0)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff =>
        FriendlyInv b V (friendlyMargin bo τ V) p d o s ∧ v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 do
    let (pMeasured, sMeasured) ← pure (p, s)
    v ← ctrl_obs V
    (a, ω, r, o) ←
      friendlyControl A b V Ω ε (friendlyMargin bo τ V) pMeasured d o s sMeasured ω r
    let aActual ← pure a
    ((p, d, s, ω, o), _) ← friendlyDyn A b V ε (friendlyMargin bo τ V) aActual r v p d o s ω
  return { robot := { pos := p, dir := d, speed := s, ω }, posObs := o, r, vObs := v }

theorem dwpfs_eq (A b bo τ V Ω ε : ℝ) (hA : 0 ≤ A) (hb : 0 < b) (hV : 0 ≤ V)
    (p d o v : Vec2) (s ω r : ℝ) :
    dynamicWindowPFS A b bo τ V Ω ε ⟨p, d, s, ω⟩ o v r = dynamicWindowPFS' A b bo τ V Ω ε hA hb hV p d o v s ω r := by
  rfl

/-- Journal Theorem 3: the coarse safety invariant and the refined obstacleProg diamond. -/
theorem dynamicWindowPFS_safe_sq :
    ∀ A b bo τ V Ω ε p d o v s ω r,
      Bounds A b V ε → 0 ≤ τ → 0 < bo → FriendlyInitialSq bo τ V p d o v s →
        ∀ res ∈ SetM.run (dynamicWindowPFS A b bo τ V Ω ε ⟨p, d, s, ω⟩ o v r),
          PassiveFriendlySafeSq bo τ V ε res.robot.pos res.posObs res.vObs res.robot.speed := by
  intro A b bo τ V Ω ε p d o v s ω r hbounds hτ hbo hinit res hrun
  rw [dwpfs_eq A b bo τ V Ω ε hbounds.1 hbounds.2.1 hbounds.2.2.1] at hrun
  have hinv := (dynamicWindowPFS'.spec A b bo τ V Ω ε hbounds.1 hbounds.2.1 hbounds.2.2.1
    p d o v s ω r).le_wp (show FriendlyInv b V (friendlyMargin bo τ V) p d o s ∧
      v 0 ^ 2 + v 1 ^ 2 ≤ V ^ 2 from by
        rcases hinit with ⟨rfl, _, hv, hd⟩
        exact ⟨⟨le_rfl, hd, by simp⟩, hv⟩) res hrun
  constructor
  · intro hpos
    apply clearance_sq (friendlyMargin bo τ V) _ _
      (add_nonneg (div_nonneg (sq_nonneg V) (by positivity)) (mul_nonneg hτ hbounds.2.2.1))
    have hclear := hinv.1.2.2 hpos
    have hstop : 0 ≤ stopDist b res.robot.speed :=
      div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hbounds.2.1.le)
    have hmove := div_nonneg (mul_nonneg hbounds.2.2.1 hinv.1.1) hbounds.2.1.le
    linarith
  · rintro so do_ ⟨hs, hsq, hcons, hgap⟩
    exact obstacle_friendly_stop bo τ V ε _ _ _ do_ so hbo hτ hbounds.2.2.1 hbounds.2.2.2
      hinv.2 hs hsq hcons hgap

noncomputable def waypointCtrl (A b ε g Δg Vg p s : ℝ) :=
  waypointControl A b ε g Δg Vg p s

@[spec] theorem waypointCtrl_spec (A b ε g Δg Vg p s : ℝ) :
    ⦃WaypointInv b g Δg Vg p s⦄ waypointCtrl A b ε g Δg Vg p s
    ⦃fun a => WaypointReady A b ε g Δg Vg p s a⦄ := by
  unfold waypointCtrl waypointControl
  dsimp only
  vcgen
  all_goals simp_all (config := { zetaDelta := true }) [SetM.run]

noncomputable def waypointDyn (_A _b ε _g _Δg _Vg p s a : ℝ) :=
  evolve (lineMotion a, timeODE) (lineDomain ε) ((p, s), 0)

@[spec] theorem waypointDyn_spec (A b ε g Δg Vg p s a : ℝ)
    (hbounds : WaypointBounds A b ε Δg Vg) :
    ⦃WaypointReady A b ε g Δg Vg p s a⦄ waypointDyn A b ε g Δg Vg p s a
    ⦃fun ((p, s), _t) => WaypointInv b g Δg Vg p s⦄ :=
  ⟨waypoint_phase A b ε g Δg Vg p s a hbounds⟩

noncomputable def dynamicWindowWP' (A b ε g Δg Vg p s : ℝ) (hbounds : WaypointBounds A b ε Δg Vg) :
    SetM WaypointResult
    requires WaypointInv b g Δg Vg p s
    ensures res => WaypointInv b g Δg Vg res.pos res.speed
    := do
  let mut (p, s) := (p, s)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => WaypointInv b g Δg Vg p s do
    let a ← waypointCtrl A b ε g Δg Vg p s
    ((p, s), _) ← waypointDyn A b ε g Δg Vg p s a
  return { pos := p, speed := s }

theorem dwwp_eq (A b ε g Δg Vg p s : ℝ) (hbounds : WaypointBounds A b ε Δg Vg) :
    dynamicWindowWP A b ε g Δg Vg p s = dynamicWindowWP' A b ε g Δg Vg p s hbounds := by rfl

noncomputable def waypointStep (A b ε g Δg Vg : ℝ) (st : ℝ × ℝ) : SetM (ℝ × ℝ) := do
  let a ← waypointControl A b ε g Δg Vg st.1 st.2
  let (res, _t) ← evolve (lineMotion a, timeODE) (lineDomain ε) (st, 0)
  return res

theorem dwwp_eq_loop (A b ε g Δg Vg p s : ℝ) :
    dynamicWindowWP A b ε g Δg Vg p s = (do
      let (p, s) ← finiteLoop (waypointStep A b ε g Δg Vg) (p, s)
      return ({ pos := p, speed := s } : WaypointResult)) := by
  unfold dynamicWindowWP finiteLoop
  simp only [← forIn_range_repeat]
  simp only [waypointStep, bind_assoc, pure_bind, Prod.mk.eta]

theorem waypoint_arbitrary_control (A b ε g Δg Vg p s a : ℝ)
    (hp : p ≤ g - Δg) (hs : s ≤ Vg) (ha : -b ≤ a)
    (haV : a ≤ (Vg - s) / ε) (haA : a ≤ A) :
    a ∈ SetM.run (waypointControl A b ε g Δg Vg p s) := by
  apply Or.inr
  apply Or.inr
  apply Or.inr
  simp only [ite_eq_left (And.intro hp hs)]
  exact ⟨ha, haV, haA⟩

theorem waypoint_step_run (A b ε g Δg Vg p s a T : ℝ)
    (hctrl : a ∈ SetM.run (waypointControl A b ε g Δg Vg p s))
    (hs : 0 ≤ s) (hT : 0 ≤ T) (hTε : T ≤ ε) (hsT : 0 ≤ s + a * T) :
    (p + s * T + a / 2 * T ^ 2, s + a * T) ∈
      SetM.run (waypointStep A b ε g Δg Vg (p, s)) := by
  unfold waypointStep
  apply mem_run_bind_of (x := a) hctrl
  apply mem_run_bind_of (x := ((p + s * T + a / 2 * T ^ 2, s + a * T), T))
    (line_evolution a ε p s T hs hT hTε hsT)
  exact Set.mem_singleton _

theorem waypoint_coast_reach (A b ε g Δg Vg s : ℝ) (hA : 0 ≤ A) (hb : 0 < b)
    (hε : 0 < ε) (hs : 0 < s) (hsV : s ≤ Vg) (n : ℕ) :
    ∀ p : ℝ, g - Δg < p + (n : ℝ) * (s * ε) →
      ∃ pr, Reach (waypointStep A b ε g Δg Vg) (p, s) (pr, s) ∧ g - Δg < pr := by
  induction n with
  | zero =>
    intro p hp
    exact ⟨p, reach_refl _ _, by simpa using hp⟩
  | succ n ih =>
    intro p hp
    by_cases hdone : g - Δg < p
    · exact ⟨p, reach_refl _ _, hdone⟩
    · have hctrl := waypoint_arbitrary_control A b ε g Δg Vg p s 0
        (le_of_not_gt hdone) hsV (by linarith) (div_nonneg (sub_nonneg.mpr hsV) hε.le) hA
      have hstep := waypoint_step_run A b ε g Δg Vg p s 0 ε hctrl hs.le hε.le le_rfl (by linarith)
      simp only [zero_div, zero_mul, add_zero] at hstep
      obtain ⟨pr, hreach, hpr⟩ := ih (p + s * ε) (by push_cast at hp; linarith)
      exact ⟨pr, reach_prepend _ _ _ _ hstep hreach, hpr⟩

/-- Journal Theorem 11: universal waypoint bound and a successful run into the goal region. -/
theorem dynamicWindowWP_live :
    ∀ A b ε g Δg Vg p s,
      WaypointBounds A b ε Δg Vg → (s = 0 ∧ p < g - Δg) →
        (∀ res ∈ SetM.run (dynamicWindowWP A b ε g Δg Vg p s),
          res.pos < g + Δg) ∧
        (∃ res ∈ SetM.run (dynamicWindowWP A b ε g Δg Vg p s),
          g - Δg < res.pos) := by
  intro A b ε g Δg Vg p s hbounds hinit
  rcases hinit with ⟨rfl, hp⟩
  have hA := hbounds.1
  have hb := hbounds.2.1
  have hε := hbounds.2.2.1
  have hVg := hbounds.2.2.2.1
  have hΔg := hbounds.2.2.2.2
  have hV : 0 ≤ Vg := by nlinarith
  have hstopV : 0 ≤ stopDist b Vg := div_nonneg (sq_nonneg _) (by positivity)
  have hΔ : 0 < Δg := by nlinarith
  constructor
  · intro res hrun
    rw [dwwp_eq A b ε g Δg Vg p 0 hbounds] at hrun
    have hinit : WaypointInv b g Δg Vg p 0 := by
      exact ⟨le_rfl, hV, by simpa [stopDist] using (show p < g + Δg by linarith)⟩
    have hinv := (dynamicWindowWP'.spec A b ε g Δg Vg p 0 hbounds).le_wp hinit res hrun
    have hstop : 0 ≤ stopDist b res.speed := div_nonneg (sq_nonneg _) (by positivity)
    linarith [hinv.2.2]
  · have hctrl := waypoint_arbitrary_control A b ε g Δg Vg p 0 A hp.le hV
      (by linarith) ((le_div_iff₀ hε).mpr (by nlinarith)) le_rfl
    have hstep := waypoint_step_run A b ε g Δg Vg p 0 A ε hctrl le_rfl hε.le le_rfl
      (by positivity)
    simp only [zero_mul, add_zero, zero_add] at hstep
    have hu : 0 < A * ε := mul_pos hA hε
    have huV : A * ε ≤ Vg := by nlinarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((g - Δg - (p + A / 2 * ε ^ 2)) / (A * ε * ε))
    have hprogress : g - Δg < p + A / 2 * ε ^ 2 + (n : ℝ) * (A * ε * ε) := by
      have h := (div_lt_iff₀ (mul_pos hu hε)).mp hn
      linarith
    obtain ⟨pr, hreach, hpr⟩ := waypoint_coast_reach A b ε g Δg Vg (A * ε) hA.le hb hε hu huV
      n (p + A / 2 * ε ^ 2) hprogress
    apply Exists.intro { pos := pr, speed := A * ε }
    apply And.intro ?_ hpr
    rw [dwwp_eq_loop]
    apply mem_run_bind_of (x := (pr, A * ε))
      (reach_run _ _ _ (reach_prepend _ _ _ _ hstep hreach))
    exact Set.mem_singleton _

noncomputable def intersectionCtrl (A b Vmin ε p s o v : ℝ) :=
  intersectionControl A b Vmin ε p s o v

@[spec] theorem intersectionCtrl_spec (A b Vmin ε p s o v : ℝ) :
    ⦃IntersectionInv A b Vmin p s o v⦄ intersectionCtrl A b Vmin ε p s o v
    ⦃fun a => IntersectionReady A b Vmin ε p s o v a⦄ := by
  unfold intersectionCtrl intersectionControl
  dsimp only
  vcgen
  case vc4 =>
    have hstop := intersection_fallback A b Vmin ε p s o v (by assumption)
      (by assumption) (by assumption) (by assumption)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hstop⟩)))
  case vc5 => simp_all [stopDist]
  all_goals simp_all (config := { zetaDelta := true }) [SetM.run]

noncomputable def intersectionDyn (_A _b Vmin ε p s o v a ao : ℝ) :=
  evolve (intersectionMotion a ao, timeODE) (intersectionDomain ε Vmin) ((p, s, o, v), 0)

@[spec] theorem intersectionDyn_spec (A b Vmin ε p s o v a ao : ℝ)
    (hA : 0 < A) (hb : 0 < b) (hV : 0 < Vmin) (hε : 0 < ε) :
    ⦃0 ≤ s ∧ Vmin ≤ v ∧ ao ≤ A ∧ IntersectionReady A b Vmin ε p s o v a⦄
      intersectionDyn A b Vmin ε p s o v a ao
    ⦃fun ((p, s, o, v), _t) => IntersectionInv A b Vmin p s o v⦄ := by
  constructor
  rintro ⟨hs, hv, hao, hready⟩
  exact intersection_phase A b Vmin ε p s o v a ao hA hb hV hε hs hv hao hready

noncomputable def dynamicWindowCX' (A b Vmin ε p s o v : ℝ)
    (hA : 0 < A) (hb : 0 < b) (hV : 0 < Vmin) (hε : 0 < ε) : SetM IntersectionResult
    requires IntersectionInv A b Vmin p s o v
    ensures res => IntersectionInv A b Vmin res.pos res.speed res.posObs res.vObs
    := do
  let mut (p, s, o, v) := (p, s, o, v)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => IntersectionInv A b Vmin p s o v do
    let ao ← driveActual A b
    let a ← intersectionCtrl A b Vmin ε p s o v
    ((p, s, o, v), _) ← intersectionDyn A b Vmin ε p s o v a ao
  return { pos := p, speed := s, posObs := o, vObs := v }

theorem dwcx_eq (A b Vmin ε p s o v : ℝ)
    (hA : 0 < A) (hb : 0 < b) (hV : 0 < Vmin) (hε : 0 < ε) :
    dynamicWindowCX A b Vmin ε p s o v = dynamicWindowCX' A b Vmin ε p s o v hA hb hV hε := by rfl

theorem driveActual_mem (A b a : ℝ) (ha : -b ≤ a) (hA : a ≤ A) :
    a ∈ SetM.run (driveActual A b) := by
  exact ⟨ha, hA⟩

theorem intersection_after_control (A b Vmin ε p s o v a : ℝ)
    (hafter : AfterX p o) (ha : -b ≤ a) (hA : a ≤ A) :
    a ∈ SetM.run (intersectionControl A b Vmin ε p s o v) := by
  rw [intersectionControl, ite_eq_left hafter]
  exact driveActual_mem A b a ha hA

theorem intersection_stopped_control (A b Vmin ε p o v : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b) :
    0 ∈ SetM.run (intersectionControl A b Vmin ε p 0 o v) := by
  by_cases hafter : AfterX p o
  · exact intersection_after_control A b Vmin ε p 0 o v 0 hafter (by linarith) hA
  · rw [intersectionControl, ite_eq_right hafter,
      ite_eq_right (show ¬PassFaster A Vmin ε p 0 o v by simp [PassFaster]),
      ite_eq_right (show ¬PassCoast Vmin p 0 o by simp [PassCoast])]
    apply Or.inr
    apply Or.inl
    simp only [ite_eq_left (rfl : (0 : ℝ) = 0)]
    exact Set.mem_singleton _

noncomputable def intersectionStep (A b Vmin ε : ℝ) (st : ℝ × ℝ × ℝ × ℝ) :
    SetM (ℝ × ℝ × ℝ × ℝ) := do
  let ao ← driveActual A b
  let a ← intersectionControl A b Vmin ε st.1 st.2.1 st.2.2.1 st.2.2.2
  let (res, _t) ← evolve (intersectionMotion a ao, timeODE) (intersectionDomain ε Vmin) (st, 0)
  return res

theorem dwcx_eq_loop (A b Vmin ε p s o v : ℝ) :
    dynamicWindowCX A b Vmin ε p s o v = (do
      let (p, s, o, v) ← finiteLoop (intersectionStep A b Vmin ε) (p, s, o, v)
      return ({ pos := p, speed := s, posObs := o, vObs := v } : IntersectionResult)) := by
  unfold dynamicWindowCX finiteLoop
  simp only [← forIn_range_repeat]
  simp only [intersectionStep, bind_assoc, pure_bind, Prod.mk.eta]

theorem intersection_step_run (A b Vmin ε p s o v a T : ℝ)
    (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hctrl : a ∈ SetM.run (intersectionControl A b Vmin ε p s o v))
    (hs : 0 ≤ s) (hv : Vmin ≤ v) (hT : 0 ≤ T) (hTε : T ≤ ε) (hsT : 0 ≤ s + a * T) :
    (p + s * T + a / 2 * T ^ 2, s + a * T, o + v * T, v) ∈
      SetM.run (intersectionStep A b Vmin ε (p, s, o, v)) := by
  unfold intersectionStep
  apply mem_run_bind_of (x := 0) (driveActual_mem A b 0 (by linarith) hA)
  apply mem_run_bind_of (x := a) hctrl
  apply mem_run_bind_of (x := ((p + s * T + a / 2 * T ^ 2, s + a * T, o + v * T, v), T))
    (intersection_evolution a ε Vmin p s o v T hs hv hT hTε hsT)
  exact Set.mem_singleton _

theorem intersection_wait_reach (A b Vmin ε p v : ℝ)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (_hV : 0 < Vmin) (hε : 0 < ε) (hv : Vmin ≤ v) (n : ℕ) :
    ∀ o : ℝ, 0 < o + (n : ℝ) * (v * ε) →
      ∃ or_, Reach (intersectionStep A b Vmin ε) (p, 0, o, v) (p, 0, or_, v) ∧ 0 < or_ := by
  induction n with
  | zero =>
    intro o ho
    exact ⟨o, reach_refl _ _, by simpa using ho⟩
  | succ n ih =>
    intro o ho
    by_cases hdone : 0 < o
    · exact ⟨o, reach_refl _ _, hdone⟩
    · have hctrl := intersection_stopped_control A b Vmin ε p o v hA hb
      have hstep := intersection_step_run A b Vmin ε p 0 o v 0 ε hA hb hctrl le_rfl hv hε.le
        le_rfl (by norm_num)
      simp only [zero_mul, zero_div, add_zero] at hstep
      obtain ⟨or_, hreach, hor⟩ := ih (o + v * ε) (by push_cast at ho; linarith)
      exact ⟨or_, reach_prepend _ _ _ _ hstep hreach, hor⟩

theorem intersection_coast_reach (A b Vmin ε s v : ℝ)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hV : 0 < Vmin) (hε : 0 < ε) (hs : 0 < s)
    (hv : Vmin ≤ v) (n : ℕ) :
    ∀ p o : ℝ, 0 < o → 0 < p + (n : ℝ) * (s * ε) →
      ∃ pr or_, Reach (intersectionStep A b Vmin ε) (p, s, o, v) (pr, s, or_, v) ∧ 0 < pr := by
  induction n with
  | zero =>
    intro p o ho hp
    exact ⟨p, o, reach_refl _ _, by simpa using hp⟩
  | succ n ih =>
    intro p o ho hp
    by_cases hdone : 0 < p
    · exact ⟨p, o, reach_refl _ _, hdone⟩
    · have hctrl := intersection_after_control A b Vmin ε p s o v 0 (Or.inr ho) (by linarith) hA
      have hstep := intersection_step_run A b Vmin ε p s o v 0 ε hA hb hctrl hs.le hv hε.le
        le_rfl (by linarith)
      simp only [zero_mul, zero_div, add_zero] at hstep
      obtain ⟨pr, or_, hreach, hpr⟩ := ih (p + s * ε) (o + v * ε) (by nlinarith)
        (by push_cast at hp; linarith)
      exact ⟨pr, or_, reach_prepend _ _ _ _ hstep hreach, hpr⟩

/-- Journal Theorem 12: collision exclusion and a successful intersection crossing. -/
theorem dynamicWindowCX_live :
    ∀ A b Vmin ε p s o v,
      (0 < A ∧ 0 < b ∧ 0 < ε ∧ 0 < Vmin) → (s = 0 ∧ Vmin ≤ v ∧ p < 0) →
        (∀ res ∈ SetM.run (dynamicWindowCX A b Vmin ε p s o v),
          res.pos = 0 → res.posObs ≠ 0) ∧
        (∃ res ∈ SetM.run (dynamicWindowCX A b Vmin ε p s o v),
          0 < res.pos) := by
  intro A b Vmin ε p s o v hbounds hinit
  rcases hbounds with ⟨hA, hb, hε, hV⟩
  rcases hinit with ⟨rfl, hv, hp⟩
  constructor
  · intro res hrun
    rw [dwcx_eq A b Vmin ε p 0 o v hA hb hV hε] at hrun
    apply intersection_safe A b Vmin _ _ _ _ hb
    apply (dynamicWindowCX'.spec A b Vmin ε p 0 o v hA hb hV hε).le_wp ?_ res hrun
    exact ⟨le_rfl, hv, Or.inr (Or.inl (by simpa [stopDist] using hp))⟩
  · have hvpos : 0 < v := hV.trans_le hv
    have hve : 0 < v * ε := mul_pos hvpos hε
    obtain ⟨nw, hnw⟩ := exists_nat_gt (-o / (v * ε))
    have howait : 0 < o + (nw : ℝ) * (v * ε) := by
      have h := (div_lt_iff₀ hve).mp hnw
      linarith
    obtain ⟨owait, hwait, howait⟩ :=
      intersection_wait_reach A b Vmin ε p v hA.le hb.le hV hε hv nw o howait
    have hctrl := intersection_after_control A b Vmin ε p 0 owait v A (Or.inr howait)
      (by linarith) le_rfl
    have hu : 0 < A * ε := mul_pos hA hε
    have hstep := intersection_step_run A b Vmin ε p 0 owait v A ε hA.le hb.le hctrl le_rfl hv
      hε.le le_rfl (by simpa using hu.le)
    simp only [zero_mul, zero_add, add_zero] at hstep
    obtain ⟨nc, hnc⟩ := exists_nat_gt (-(p + A / 2 * ε ^ 2) / (A * ε * ε))
    have hprogress : 0 < p + A / 2 * ε ^ 2 + (nc : ℝ) * (A * ε * ε) := by
      have h := (div_lt_iff₀ (mul_pos hu hε)).mp hnc
      linarith
    obtain ⟨pr, or_, hcoast, hpr⟩ := intersection_coast_reach A b Vmin ε (A * ε) v
      hA.le hb.le hV hε hu hv nc (p + A / 2 * ε ^ 2) (owait + v * ε) (by linarith) hprogress
    apply Exists.intro { pos := pr, speed := A * ε, posObs := or_, vObs := v }
    apply And.intro ?_ hpr
    rw [dwcx_eq_loop]
    apply mem_run_bind_of (x := (pr, A * ε, or_, v))
      (reach_run _ _ _ (reach_trans _ _ _ _ hwait (reach_prepend _ _ _ _ hstep hcoast)))
    exact Set.mem_singleton _

/-!
## Corrected Theorem 10: Safety with Initial Obstacle-Velocity Bounds
-/

namespace Theorem10

def projectObstacle (i : Obstacle) :
    (Vec2 × Vec2 × ℝ × ℝ) × (Obstacle → Vec2) × ℝ →
      (Vec2 × Vec2 × ℝ × ℝ × Vec2) × ℝ :=
  fun ((pos, dir, speed, ω), posObs, t) => ((pos, dir, speed, ω, posObs i), t)

/-- Project an active obstacle into the single-obstacle motion model. -/
theorem obstacle_projection (ε a r : ℝ) (obsIds : Set Obstacle) (vObs : Obstacle → Vec2)
    (pos dir : Vec2) (posObs : Obstacle → Vec2) (speed ω : ℝ) (i : Obstacle) (hi : i ∈ obsIds) :
    ∀ res ∈ SetM.run (evolve (robotMotionODE a r, obstaclesQODE obsIds vObs, timeODE)
      (nobsDomain ε) ((pos, dir, speed, ω), posObs, 0)),
      projectObstacle i res ∈ SetM.run (evolve (motionODE a r (vObs i), timeODE) (domain ε)
        ((pos, dir, speed, ω, posObs i), 0)) := by
  exact (evolveSemantic_spec
    (Evolvable.denotation (robotMotionODE a r, obstaclesQODE obsIds vObs, timeODE))
    (nobsDomain ε) ((pos, dir, speed, ω), posObs, 0)).le_wp (by
    intro T hT path hevol
    apply SemanticODE.mem_evolveSemantic _ (domain ε) ((pos, dir, speed, ω, posObs i), 0) T
      (fun t => projectObstacle i (path t)) hT
    constructor
    · exact congrArg (projectObstacle i) hevol.1
    · constructor
      · intro t ht
        have h := hevol.2.1 t ht
        exact ⟨h.2, h.1⟩
      · constructor
        · intro t ht
          have hr := hevol.2.2.1 t ht
          have ho := hevol.2.2.2.1 t ht i hi
          have hp := OdeDeriv.hasDerivWithinAt_fst hr
          have hrest := OdeDeriv.hasDerivWithinAt_snd hr
          have hd := OdeDeriv.hasDerivWithinAt_fst hrest
          have hsw := OdeDeriv.hasDerivWithinAt_snd hrest
          have hs := OdeDeriv.hasDerivWithinAt_fst hsw
          have hw := OdeDeriv.hasDerivWithinAt_snd hsw
          simpa [projectObstacle, robotMotionODE, motionODE, obstaclesQODE] using
            hp.prodMk (hd.prodMk (hs.prodMk (hw.prodMk ho)))
        · exact hevol.2.2.2.2)

@[reducible]
def VelocityBounds (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ) (vObs : Obstacle → Vec2) : Prop :=
  ∀ i ∈ obsIds, ‖vObs i‖ ≤ Vobs i

noncomputable def obstacleControl' (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (vObs : Obstacle → Vec2) : SetM (Obstacle → Vec2)
    requires VelocityBounds obsIds Vobs vObs
    ensures vObs => VelocityBounds obsIds Vobs vObs
    := do
  let mut vObs := vObs
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => VelocityBounds obsIds Vobs vObs do
    let i ← chooseFrom obsIds
    let vi ← chooseFrom {vi : Vec2 | ‖vi‖ ≤ Vobs i}
    vObs := Function.update vObs i vi
  return vObs
where finally
  | spec =>
    intro j hj
    by_cases hji : i = j
    · subst j
      simpa using (show ‖vi‖ ≤ Vobs i from by assumption)
    · simpa [Function.update_of_ne (Ne.symm hji)] using
        (show VelocityBounds obsIds Vobs _ from by assumption) j hj

theorem obstacleControl_eq (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ) (vObs : Obstacle → Vec2) :
    ctrl_obstacles obsIds Vobs vObs = obstacleControl' obsIds Vobs vObs := by rfl

@[spec] theorem obstacleControl_spec (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (vObs : Obstacle → Vec2) :
    ⦃VelocityBounds obsIds Vobs vObs⦄ ctrl_obstacles obsIds Vobs vObs ⦃fun vObs => VelocityBounds obsIds Vobs vObs⦄ :=
  obstacleControl'.spec obsIds Vobs vObs

theorem velocity_sq (Vobs : ℝ) (vObs : Vec2) (hV : 0 ≤ Vobs) (hv : ‖vObs‖ ≤ Vobs) :
    vObs 0 ^ 2 + vObs 1 ^ 2 ≤ Vobs ^ 2 := by
  have h := (sq_le_sq₀ (norm_nonneg vObs) hV).mpr hv
  simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using h

noncomputable def unitEnergy :
    (Vec2 × Vec2 × ℝ × ℝ) × (Obstacle → Vec2) × ℝ → ℝ :=
  fun ((_p, dir, _s, _ω), _o, _t) => dir 0 ^ 2 + dir 1 ^ 2 - 1

theorem unit_preserved (ε a r : ℝ) (obsIds : Set Obstacle) (vObs : Obstacle → Vec2) :
    (fun ((_p, dir, _s, _ω), _o, _t) => UnitDirectionSq dir)
    [[evolve (robotMotionODE a r, obstaclesQODE obsIds vObs, timeODE) (nobsDomain ε)]]
    (fun ((_p, dir, _s, _ω), _o, _t) => UnitDirectionSq dir) := by
  have hprime : HasPrime
      (Evolvable.denotation (robotMotionODE a r, obstaclesQODE obsIds vObs, timeODE))
      (nobsDomain ε) unitEnergy (fun _ => 0) := by
    ode_deriv [unitEnergy, robotMotionODE, obstaclesQODE, timeODE, perp]
  simpa only [unitEnergy, sub_eq_zero, UnitDirectionSq] using
    (dIeq (ode := (robotMotionODE a r, obstaclesQODE obsIds vObs, timeODE))
      (domain := nobsDomain ε)
      (pre := fun ((_p, dir, _s, _ω), _o, _t) => UnitDirectionSq dir)
      unitEnergy (fun _ => 0) hprime (fun _ h => sub_eq_zero.mpr h) (fun _ _ => rfl))

@[reducible]
def PhysicalInv (b : ℝ) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (pos dir : Vec2) (posObs : Obstacle → Vec2) (speed : ℝ) : Prop :=
  0 ≤ speed ∧ UnitDirectionSq dir ∧
    ∀ i ∈ obsIds, 0 < speed → stopDist b speed + Vobs i * speed / b < infNorm (pos - posObs i)

@[reducible]
def Ready (b ε : ℝ) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (pos dir : Vec2) (posObs : Obstacle → Vec2) (speed a : ℝ) : Prop :=
  (a = -b ∧ PhysicalInv b obsIds Vobs pos dir posObs speed) ∨
  (speed = 0 ∧ a = 0 ∧ UnitDirectionSq dir) ∨
  (-b ≤ a ∧ 0 ≤ speed ∧ UnitDirectionSq dir ∧ (∀ i ∈ obsIds, actualMargin b (Vobs i) ε speed a < infNorm (pos - posObs i)))

noncomputable def robotControl (A b Ω ε : ℝ) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (pos _d : Vec2) (posObs : Obstacle → Vec2) (speed ω r : ℝ) :=
  ctrl_robotNobs A b Ω ε obsIds Vobs pos posObs speed ω r

@[spec] theorem robotControl_spec (A b Ω ε : ℝ) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (pos dir : Vec2) (posObs : Obstacle → Vec2) (speed ω r : ℝ) :
    ⦃PhysicalInv b obsIds Vobs pos dir posObs speed⦄ robotControl A b Ω ε obsIds Vobs pos dir posObs speed ω r
    ⦃fun (a, _ω, _r) => Ready b ε obsIds Vobs pos dir posObs speed a⦄ := by
  unfold robotControl ctrl_robotNobs
  vcgen
  all_goals simp_all (config := { zetaDelta := true })

theorem ready_direction (b ε : ℝ) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (pos dir : Vec2) (posObs : Obstacle → Vec2) (speed a : ℝ)
    (hready : Ready b ε obsIds Vobs pos dir posObs speed a) : UnitDirectionSq dir := by
  rcases hready with ⟨_, _, hd, _⟩ | ⟨_, _, hd⟩ | ⟨_, _, hd, _⟩ <;> exact hd

theorem dynamics_preserved (b ε a r : ℝ) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (vObs : Obstacle → Vec2) (pos dir : Vec2) (posObs : Obstacle → Vec2) (speed ω : ℝ)
    (hb : 0 < b) (hε : 0 < ε) (hV : ∀ i ∈ obsIds, 0 ≤ Vobs i)
    (hv : VelocityBounds obsIds Vobs vObs) (hready : Ready b ε obsIds Vobs pos dir posObs speed a) :
    ∀ res ∈ SetM.run (evolve (robotMotionODE a r, obstaclesQODE obsIds vObs, timeODE)
      (nobsDomain ε) ((pos, dir, speed, ω), posObs, 0)),
      let ((pr, dr, sr, _ωr), or_, _t) := res
      PhysicalInv b obsIds Vobs pr dr or_ sr := by
  rintro ⟨⟨pr, dr, sr, ωr⟩, or_, t⟩ hrun
  have hdom := dW (ode := (robotMotionODE a r, obstaclesQODE obsIds vObs, timeODE))
    (domain := nobsDomain ε) (pre := fun _ => True) (fun _ h => h)
    ((pos, dir, speed, ω), posObs, 0) trivial ((pr, dr, sr, ωr), or_, t) hrun
  have hd := unit_preserved ε a r obsIds vObs ((pos, dir, speed, ω), posObs, 0)
    (ready_direction b ε obsIds Vobs pos dir posObs speed a hready) ((pr, dr, sr, ωr), or_, t) hrun
  apply And.intro hdom.1 (And.intro hd ?_)
  intro i hi hpos
  have hproj := obstacle_projection ε a r obsIds vObs pos dir posObs speed ω i hi ((pr, dr, sr, ωr), or_, t) hrun
  have hlocal : ActualReady b (Vobs i) ε pos dir (posObs i) speed a := by
    rcases hready with ⟨ha, hs, hd, hclear⟩ | ⟨hs, ha, hd⟩ | ⟨ha, hs, hd, hsafe⟩
    · exact Or.inl ⟨ha, hs, hd, hclear i hi⟩
    · exact Or.inr (Or.inl ⟨hs, ha, hd⟩)
    · exact Or.inr (Or.inr ⟨ha, hs, hd, hsafe i hi⟩)
  have hdy : ((pr, dr, sr, ωr, or_ i), t) ∈
      SetM.run (actualDyn b (Vobs i) ε a r (vObs i) pos dir (posObs i) speed ω) :=
    hproj
  have hinv := (actualDyn_spec b (Vobs i) ε a r hb (hV i hi) hε
    (vObs i) pos dir (posObs i) speed ω).le_wp ⟨velocity_sq (Vobs i) (vObs i) (hV i hi) (hv i hi), hlocal⟩ _ hdy
  exact hinv.2.2 hpos

noncomputable def dynamics (_b ε a r : ℝ) (obsIds : Set Obstacle) (_V : Obstacle → ℝ)
    (vObs : Obstacle → Vec2) (pos dir : Vec2) (posObs : Obstacle → Vec2) (speed ω : ℝ) :=
  evolve (robotMotionODE a r, obstaclesQODE obsIds vObs, timeODE)
    (nobsDomain ε) ((pos, dir, speed, ω), posObs, 0)

@[spec] theorem dynamics_spec (b ε a r : ℝ) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (vObs : Obstacle → Vec2) (pos dir : Vec2) (posObs : Obstacle → Vec2) (speed ω : ℝ)
    (hb : 0 < b) (hε : 0 < ε) (hV : ∀ i ∈ obsIds, 0 ≤ Vobs i) :
    ⦃VelocityBounds obsIds Vobs vObs ∧ Ready b ε obsIds Vobs pos dir posObs speed a⦄ dynamics b ε a r obsIds Vobs vObs pos dir posObs speed ω
    ⦃fun ((pos, dir, speed, _ω), posObs, _) => PhysicalInv b obsIds Vobs pos dir posObs speed⦄ := by
  constructor
  rintro ⟨hv, hready⟩
  exact dynamics_preserved b ε a r obsIds Vobs vObs pos dir posObs speed ω hb hε hV hv hready

noncomputable def dynamicWindowNobs' (A b Ω ε : ℝ) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (pos dir : Vec2) (posObs vObs : Obstacle → Vec2) (speed ω r : ℝ)
    (hb : 0 < b) (hε : 0 < ε) (hV : ∀ i ∈ obsIds, 0 ≤ Vobs i) :
    SetM NobsResult
    requires PhysicalInv b obsIds Vobs pos dir posObs speed ∧ VelocityBounds obsIds Vobs vObs
    ensures res => PhysicalInv b obsIds Vobs res.robot.pos res.robot.dir res.posObs res.robot.speed ∧ VelocityBounds obsIds Vobs res.vObs
    := do
  let mut (pos, dir, posObs, speed, ω, r, vObs, a) := (pos, dir, posObs, speed, ω, r, vObs, 0)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => PhysicalInv b obsIds Vobs pos dir posObs speed ∧ VelocityBounds obsIds Vobs vObs do
    vObs ← ctrl_obstacles obsIds Vobs vObs
    (a, ω, r) ← robotControl A b Ω ε obsIds Vobs pos dir posObs speed ω r
    ((pos, dir, speed, ω), posObs, _) ← dynamics b ε a r obsIds Vobs vObs pos dir posObs speed ω
  return { robot := { pos, dir, speed, ω }, posObs, vObs, r }

theorem dynamicWindowNobs_eq (A b Ω ε : ℝ) (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
    (pos dir : Vec2) (posObs vObs : Obstacle → Vec2) (speed ω r : ℝ)
    (hb : 0 < b) (hε : 0 < ε) (hV : ∀ i ∈ obsIds, 0 ≤ Vobs i) :
    dynamicWindowNobs A b Ω ε obsIds Vobs ⟨pos, dir, speed, ω⟩ posObs vObs r = dynamicWindowNobs' A b Ω ε obsIds Vobs pos dir posObs vObs speed ω r hb hε hV := by rfl

/-- Journal Theorem 10, with initial bounds on the tracked obstacles' velocities. -/
theorem dynamicWindowNobs_safe_sq :
    ∀ A b Ω ε (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
      (pos dir : Vec2) (posObs vObs : Obstacle → Vec2) speed ω r,
      (0 ≤ A ∧ 0 < b ∧ 0 ≤ Ω ∧ 0 < ε) → (∀ i ∈ obsIds, 0 ≤ Vobs i) →
      (speed = 0 ∧ r ≠ 0 ∧ UnitDirectionSq dir) → (∀ i ∈ obsIds, ‖vObs i‖ ≤ Vobs i) →
        ∀ res ∈ SetM.run (dynamicWindowNobs A b Ω ε obsIds Vobs ⟨pos, dir, speed, ω⟩ posObs vObs r),
          res.robot.speed ≠ 0 → ∀ i ∈ obsIds, 0 < infNorm (res.robot.pos - res.posObs i) := by
  intro A b Ω ε obsIds Vobs pos dir posObs vObs speed ω r hbounds hV hinit hv res hrun hspeed i hi
  rw [dynamicWindowNobs_eq A b Ω ε obsIds Vobs pos dir posObs vObs speed ω r hbounds.2.1 hbounds.2.2.2 hV] at hrun
  have hstart : PhysicalInv b obsIds Vobs pos dir posObs speed ∧ VelocityBounds obsIds Vobs vObs := by
    rcases hinit with ⟨rfl, _, hd⟩
    exact ⟨⟨le_rfl, hd, by simp⟩, hv⟩
  have hinv := (dynamicWindowNobs'.spec A b Ω ε obsIds Vobs pos dir posObs vObs speed ω r hbounds.2.1 hbounds.2.2.2 hV).le_wp
    hstart res hrun
  have hpos : 0 < res.robot.speed := lt_of_le_of_ne hinv.1.1 hspeed.symm
  have hclear := hinv.1.2.2 i hi hpos
  have hstop : 0 ≤ stopDist b res.robot.speed :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hbounds.2.1.le)
  have hmove := div_nonneg (mul_nonneg (hV i hi) hinv.1.1) hbounds.2.1.le
  linarith

end Theorem10

/-! ## The challenge statements

The challenge states the theorems with the journal's norms. The theorems above use the archive's
polynomial forms; the lemmas here translate between the two. -/

/-- The robot is stopped, apart from the obstacle, with a unit heading: the initial state of
archive Theorems 1, 2 and 5--9. -/
@[reducible]
def Initial (robot : Robot) (posObs : Vec2) : Prop :=
  robot.speed = 0 ∧ 0 < ‖robot.pos - posObs‖ ∧ UnitDirection robot.dir

/-- Passive safety, journal (26): no collision while the robot drives. -/
@[reducible]
def PassiveSafe (robot : Robot) (posObs : Vec2) : Prop :=
  0 < robot.speed → 0 < ‖robot.pos - posObs‖

/-- The initial state of archive Theorem 3: the robot is stopped with a unit heading, the
obstacle is beyond its stopping distance `η_obs`, and its velocity is bounded. -/
@[reducible]
def FriendlyInitial (bObs τ Vobs : ℝ) (robot : Robot) (posObs vObs : Vec2) : Prop :=
  robot.speed = 0 ∧ friendlyMargin bObs τ Vobs < infNorm (robot.pos - posObs) ∧
    ‖vObs‖ ≤ Vobs ∧ UnitDirection robot.dir

/-- Passive-friendly safety, journal `ψ_pfs`. While driving, the robot keeps the obstacle's
stopping distance `η_obs`. From such a clearance, the refined obstacle of Model 5, moving with
the speed and direction of its current velocity, can come to a stop without a collision
(journal (35)); the robot does not move in that program. -/
@[reducible]
def PassiveFriendlySafe (bObs τ Vobs ε : ℝ) (robot : Robot) (posObs vObs : Vec2) : Prop :=
  (0 < robot.speed → friendlyMargin bObs τ Vobs < ‖robot.pos - posObs‖) ∧
  (∀ (speedObs : ℝ) (dirObs : Vec2),
    speedObs = ‖vObs‖ → speedObs • dirObs = vObs →
      friendlyMargin bObs τ Vobs < ‖robot.pos - posObs‖ →
      ∃ res ∈ SetM.run (obstacleProg bObs Vobs ε dirObs posObs speedObs),
        0 < ‖robot.pos - res.1‖ ∧ res.2 = 0)

theorem initial_sq {robot : Robot} {o : Vec2} (h : Initial robot o) :
    InitialSq robot.pos robot.dir o robot.speed :=
  ⟨h.1, (norm_sub_pos_iff _ o).mp h.2.1, (unitDirection_iff _).mp h.2.2⟩

theorem passiveSafe_of_sq {robot : Robot} {o : Vec2}
    (h : PassiveSafeSq robot.pos o robot.speed) : PassiveSafe robot o :=
  fun hs => (norm_sub_pos_iff _ o).mpr (h hs)

theorem friendlyInitial_sq {bo τ V : ℝ} {robot : Robot} {o v : Vec2}
    (h : FriendlyInitial bo τ V robot o v) :
    FriendlyInitialSq bo τ V robot.pos robot.dir o v robot.speed :=
  ⟨h.1, h.2.1, by rw [← norm_sq_vec2]; exact pow_le_pow_left₀ (norm_nonneg _) h.2.2.1 2,
    (unitDirection_iff _).mp h.2.2.2⟩

theorem passiveFriendlySafe_of_sq {bo τ V ε : ℝ} (hfm : 0 ≤ friendlyMargin bo τ V)
    {robot : Robot} {o v : Vec2} (h : PassiveFriendlySafeSq bo τ V ε robot.pos o v robot.speed) :
    PassiveFriendlySafe bo τ V ε robot o v := by
  refine ⟨fun hs => (lt_norm_sub_iff hfm _ o).mpr (h.1 hs), ?_⟩
  intro so do_ hso hdir hclear
  obtain ⟨res, hres, hsep, hstop⟩ := h.2 so do_
    ⟨hso ▸ norm_nonneg _, by rw [hso, norm_sq_vec2], hdir, (lt_norm_sub_iff hfm _ o).mp hclear⟩
  exact ⟨res, hres, (norm_sub_pos_iff _ res.1).mpr hsep, hstop⟩

theorem dynamicWindowSS_safe :
    ∀ A b Ω ε robot posObs r,
      Bounds A b 0 ε → Initial robot posObs →
        ∀ res ∈ SetM.run (dynamicWindowSS A b Ω ε robot posObs r),
          0 < ‖res.robot.pos - res.posObs‖ := by
  intro A b Ω ε ⟨p, d, s, ω⟩ o r hB hI res hres
  exact (norm_sub_pos_iff _ _).mpr
    (dynamicWindowSS_safe_sq A b Ω ε p d o s ω r hB (initial_sq hI) res hres)

theorem dynamicWindowPS_safe :
    ∀ A b Vobs Ω ε robot posObs vObs r,
      Bounds A b Vobs ε → Initial robot posObs →
        ∀ res ∈ SetM.run (dynamicWindowPS A b Vobs Ω ε robot posObs vObs r),
          PassiveSafe res.robot res.posObs := by
  intro A b V Ω ε ⟨p, d, s, ω⟩ o v r hB hI res hres
  exact passiveSafe_of_sq
    (dynamicWindowPS_safe_sq A b V Ω ε p d o v s ω r hB (initial_sq hI) res hres)

theorem dynamicWindowPFS_safe :
    ∀ A b bObs τ Vobs Ω ε robot posObs vObs r,
      Bounds A b Vobs ε → 0 ≤ τ → 0 < bObs → FriendlyInitial bObs τ Vobs robot posObs vObs →
        ∀ res ∈ SetM.run (dynamicWindowPFS A b bObs τ Vobs Ω ε robot posObs vObs r),
          PassiveFriendlySafe bObs τ Vobs ε res.robot res.posObs res.vObs := by
  intro A b bo τ V Ω ε ⟨p, d, s, ω⟩ o v r hB hτ hbo hI res hres
  exact passiveFriendlySafe_of_sq (friendlyMargin_nonneg hbo hτ hB.2.2.1)
    (dynamicWindowPFS_safe_sq A b bo τ V Ω ε p d o v s ω r hB hτ hbo (friendlyInitial_sq hI)
      res hres)

theorem dynamicWindowPOS_safe :
    ∀ A b Vobs Ω ε γ robot posObs vObs r β visible,
      Bounds A b Vobs ε → 0 < γ →
      (Initial robot posObs ∧ β = 0 ∧ r ≠ 0) →
        ∀ res ∈ SetM.run (dynamicWindowPOS A b Vobs Ω ε γ robot posObs vObs r β visible),
          0 < res.robot.speed → 0 < ‖res.robot.pos - res.posObs‖ ∨
            (res.visible = false ∧ |res.β| < γ) := by
  intro A b V Ω ε γ ⟨p, d, s, ω⟩ o v r β vis hB hγ hI res hres hs
  exact (dynamicWindowPOS_safe_sq A b V Ω ε γ p d o v s ω r β vis hB hγ
    ⟨initial_sq hI.1, hI.2⟩ res hres hs).imp_left (norm_sub_pos_iff _ _).mpr

theorem dynamicWindowPSA_safe :
    ∀ A b Vobs Ω ε robot posObs vObs r,
      Bounds A b Vobs ε → Initial robot posObs →
        ∀ res ∈ SetM.run (dynamicWindowPSA A b Vobs Ω ε robot posObs vObs r),
          PassiveSafe res.robot res.posObs := by
  intro A b V Ω ε ⟨p, d, s, ω⟩ o v r hB hI res hres
  exact passiveSafe_of_sq
    (dynamicWindowPSA_safe_sq A b V Ω ε p d o v s ω r hB (initial_sq hI) res hres)

theorem dynamicWindowPSLU_safe :
    ∀ A b Vobs Ω ε Δp robot posObs vObs r,
      Bounds A b Vobs ε → 0 ≤ Δp → Initial robot posObs →
        ∀ res ∈ SetM.run (dynamicWindowPSLU A b Vobs Ω ε Δp robot posObs vObs r),
          PassiveSafe res.robot res.posObs := by
  intro A b V Ω ε Δp ⟨p, d, s, ω⟩ o v r hB hΔ hI res hres
  exact passiveSafe_of_sq
    (dynamicWindowPSLU_safe_sq A b V Ω ε Δp p d o v s ω r hB hΔ (initial_sq hI) res hres)

theorem dynamicWindowPSAP_safe :
    ∀ A b Vobs Ω ε Δa robot posObs vObs r,
      Bounds A b Vobs ε → 0 < Δa → Δa ≤ 1 → Initial robot posObs →
        ∀ res ∈ SetM.run (dynamicWindowPSAP A b Vobs Ω ε Δa robot posObs vObs r),
          PassiveSafe res.robot res.posObs := by
  intro A b V Ω ε Δa ⟨p, d, s, ω⟩ o v r hB hΔ hΔ1 hI res hres
  exact passiveSafe_of_sq
    (dynamicWindowPSAP_safe_sq A b V Ω ε Δa p d o v s ω r hB hΔ hΔ1 (initial_sq hI) res hres)

theorem dynamicWindowPSVU_safe :
    ∀ A b Vobs Ω ε Δs robot posObs vObs r,
      Bounds A b Vobs ε → 0 ≤ Δs → Initial robot posObs →
        ∀ res ∈ SetM.run (dynamicWindowPSVU A b Vobs Ω ε Δs robot posObs vObs r),
          PassiveSafe res.robot res.posObs := by
  intro A b V Ω ε Δs ⟨p, d, s, ω⟩ o v r hB hΔ hI res hres
  exact passiveSafe_of_sq
    (dynamicWindowPSVU_safe_sq A b V Ω ε Δs p d o v s ω r hB hΔ (initial_sq hI) res hres)

theorem dynamicWindowPSNS_safe :
    ∀ A b Vobs Ω ε robot posObs vObs r,
      Bounds A b Vobs ε → Initial robot posObs →
        ∀ res ∈ SetM.run (dynamicWindowPSNS A b Vobs Ω ε robot posObs vObs r),
          PassiveSafe res.robot res.posObs := by
  intro A b V Ω ε ⟨p, d, s, ω⟩ o v r hB hI res hres
  exact passiveSafe_of_sq
    (dynamicWindowPSNS_safe_sq A b V Ω ε p d o v s ω r hB (initial_sq hI) res hres)

/-- Journal Theorem 10, with initial bounds on the tracked obstacles' velocities. -/
theorem dynamicWindowNobs_safe :
    ∀ A b Ω ε (obsIds : Set Obstacle) (Vobs : Obstacle → ℝ)
      (robot : Robot) (posObs vObs : Obstacle → Vec2) r,
      (0 ≤ A ∧ 0 < b ∧ 0 ≤ Ω ∧ 0 < ε) → (∀ i ∈ obsIds, 0 ≤ Vobs i) →
      (robot.speed = 0 ∧ r ≠ 0 ∧ UnitDirection robot.dir) →
      (∀ i ∈ obsIds, ‖vObs i‖ ≤ Vobs i) →
        ∀ res ∈ SetM.run (dynamicWindowNobs A b Ω ε obsIds Vobs robot posObs vObs r),
          res.robot.speed ≠ 0 → ∀ i ∈ obsIds, 0 < infNorm (res.robot.pos - res.posObs i) := by
  intro A b Ω ε obsIds Vobs ⟨pos, dir, speed, ω⟩ posObs vObs r hB hV hI
  exact Theorem10.dynamicWindowNobs_safe_sq A b Ω ε obsIds Vobs pos dir posObs vObs speed ω r
    hB hV ⟨hI.1, hI.2.1, (unitDirection_iff dir).mp hI.2.2⟩

end IJRR17.Direct
