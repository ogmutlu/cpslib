import CPSLib.Examples.IJRR17.Proof
import CPSLib.Examples.IJRR17.Extra.Model

/-!
# Counterexample to the Printed Journal Theorem 10

Model 12 permits zero obstacle-control updates, so an initially unbounded obstacle velocity can survive
the controller. The concrete trajectory below checks that obstruction against
the actual quantified dynamics, including the printed negative angular sign.
-/

open CPSLib Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true

namespace IJRR17
namespace Theorem10

noncomputable def e₀ : Vec2 := !₂[1, 0]
noncomputable def e₁ : Vec2 := !₂[0, 1]

noncomputable def robotPosition (t : ℝ) : Vec2 :=
  Real.sin (t ^ 2 / 2) • e₀ + (Real.cos (t ^ 2 / 2) - 1) • e₁

noncomputable def robotDirection (t : ℝ) : Vec2 :=
  Real.cos (t ^ 2 / 2) • e₀ - Real.sin (t ^ 2 / 2) • e₁

noncomputable def obstacleStart : Vec2 := 2 • e₀
noncomputable def obstacleVelocity : Vec2 := robotPosition 1 - obstacleStart
noncomputable def obstaclePosition (t : ℝ) : Vec2 := obstacleStart + t • obstacleVelocity

theorem initial_velocity_exceeds_zero_bound : 0 < ‖obstacleVelocity‖ := by
  apply norm_pos_iff.mpr
  intro hzero
  have hx := congrArg (fun u : Vec2 => u 0) hzero
  norm_num [obstacleVelocity, robotPosition, obstacleStart, e₀, e₁] at hx
  nlinarith [Real.sin_le_one (1 / 2)]

theorem position_derivative (t : ℝ) :
    HasDerivAt robotPosition (t • robotDirection t) t := by
  have hangle : HasDerivAt (fun τ : ℝ => τ ^ 2 / 2) t t := by
    convert ((hasDerivAt_id t).pow 2).div_const 2 using 1
    · rfl
    · dsimp
      ring
  have h := (hangle.sin.smul_const e₀).add ((hangle.cos.sub_const 1).smul_const e₁)
  apply h.congr_deriv
  ext i
  fin_cases i <;> simp [robotDirection, e₀, e₁] <;> ring

theorem direction_derivative (t : ℝ) :
    HasDerivAt robotDirection ((-t) • perp (robotDirection t)) t := by
  have hangle : HasDerivAt (fun τ : ℝ => τ ^ 2 / 2) t t := by
    convert ((hasDerivAt_id t).pow 2).div_const 2 using 1
    · rfl
    · dsimp
      ring
  have h := (hangle.cos.smul_const e₀).sub (hangle.sin.smul_const e₁)
  apply h.congr_deriv
  ext i
  fin_cases i <;> simp [robotDirection, e₀, e₁, perp] <;> ring

theorem collision_evolution :
    (((robotPosition 1, robotDirection 1, (1 : ℝ), (1 : ℝ)),
        (fun _ : Obstacle => robotPosition 1)), (1 : ℝ)) ∈
      SetM.run (evolve
        ((robotMotionNobs 1 1, obstaclesMotionNobs Set.univ (fun _ => obstacleVelocity)), timeODE)
        (nobsDomain 1)
        (((robotPosition 0, robotDirection 0, 0, 0), (fun _ => obstacleStart)), 0)) := by
  have hevol : IsEvolution
      (fun t => (((robotPosition t, robotDirection t, t, t),
        (fun _ : Obstacle => obstaclePosition t)), t))
      (Evolvable.denotation
        ((robotMotionNobs 1 1, obstaclesMotionNobs Set.univ (fun _ => obstacleVelocity)), timeODE))
      (nobsDomain 1)
      (((robotPosition 0, robotDirection 0, 0, 0), (fun _ => obstacleStart)), 0) 1 := by
    constructor
    · simp [obstaclePosition]
    · constructor
      · intro t ht
        exact ⟨ht.1, ht.2⟩
      · constructor
        · constructor
          · intro t ht
            simpa [robotMotionNobs] using
              ((position_derivative t).prodMk ((direction_derivative t).prodMk
                ((hasDerivAt_id t).prodMk (hasDerivAt_id t)))).hasDerivWithinAt
                (s := Set.Icc 0 1)
          · intro t ht i hi
            simpa [obstaclesMotionNobs, obstaclePosition] using
              (((hasDerivAt_id t).smul_const obstacleVelocity).const_add
                obstacleStart).hasDerivWithinAt (s := Set.Icc 0 1)
        · intro t ht
          exact (hasDerivAt_id t).hasDerivWithinAt
  have h := SemanticODE.mem_evolveSemantic _ _ _ 1 _ (by norm_num) hevol
  have hend : obstaclePosition 1 = robotPosition 1 := by
    simp only [obstaclePosition, obstacleVelocity, one_smul]
    abel
  simpa only [evolve, hend] using h

theorem obstacle_control_zero_updates (O : Set Obstacle) (V : Obstacle → ℝ)
    (v : Obstacle → Vec2) : v ∈ SetM.run (ctrl_o_nobs O V v) := by
  unfold ctrl_o_nobs
  apply run_bind _ _ 0 _ (Set.mem_univ _)
  simpa [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size] using
    (show v ∈ SetM.run (pure v) from Set.mem_singleton _)

theorem accelerating_control :
    ((1 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ SetM.run
      (ctrl_r_nobs 1 1 0 1 Set.univ (fun _ => 0)
        (robotPosition 0) (fun _ => obstacleStart) 0 0 1) := by
  apply Or.inr
  apply Or.inr
  apply run_bind _ _ 1 _ (driveActual_mem 1 1 1 (by norm_num) le_rfl)
  apply run_bind _ _ 0 _ (Set.mem_univ _)
  apply run_bind _ _ () _ (show () ∈ SetM.run (ensure (-(0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0)) from
    ⟨by norm_num, le_rfl⟩)
  apply run_bind _ _ 1 _ (Set.mem_univ _)
  apply run_bind _ _ () _ ?_
  · exact Set.mem_singleton _
  · change Curve 0 0 1 ∧ SafeNobs 1 1 Set.univ (fun _ => 0)
      (robotPosition 0) (fun _ => obstacleStart) 0 1
    norm_num [Curve, SafeNobs, actualMargin, stoppingMargin, stopDist, infNorm,
      robotPosition, obstacleStart, e₀, e₁]

noncomputable def step (A b Ω ε : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ) :
    (Vec2 × Vec2 × (Obstacle → Vec2) × ℝ × ℝ × ℝ × (Obstacle → Vec2)) →
    SetM (Vec2 × Vec2 × (Obstacle → Vec2) × ℝ × ℝ × ℝ × (Obstacle → Vec2)) :=
  fun (p, d, o, s, ω, r, v) => do
    let v ← ctrl_o_nobs O V v
    let (a, ω, r) ← ctrl_r_nobs A b Ω ε O V p o s ω r
    let (p, d, o, s, ω) ← dyn_nobs ε a r O v p d o s ω
    return (p, d, o, s, ω, r, v)

theorem program_eq_loop (A b Ω ε : ℝ) (O : Set Obstacle) (V : Obstacle → ℝ)
    (p d : Vec2) (o v : Obstacle → Vec2) (s ω r : ℝ) :
    dwnobs A b Ω ε O V p d o v s ω r = (do
      let (p, d, o, s, ω, r, v) ← finiteLoop (step A b Ω ε O V) (p, d, o, s, ω, r, v)
      return ({ p, d, o, s, ω, r, v } : NobsResult)) := by
  unfold dwnobs finiteLoop
  simp only [← forIn_range_repeat]
  simp only [step, bind_assoc, pure_bind, Prod.mk.eta]

theorem collision_dynamics :
    (robotPosition 1, robotDirection 1, (fun _ : Obstacle => robotPosition 1),
      (1 : ℝ), (1 : ℝ)) ∈
      SetM.run (dyn_nobs 1 1 1 Set.univ (fun _ => obstacleVelocity)
        (robotPosition 0) (robotDirection 0) (fun _ => obstacleStart) 0 0) := by
  unfold dyn_nobs
  apply run_bind _ _ (((robotPosition 1, robotDirection 1, (1 : ℝ), (1 : ℝ)),
    (fun _ : Obstacle => robotPosition 1)), (1 : ℝ)) _ collision_evolution
  exact Set.mem_singleton _

theorem collision_step :
    (robotPosition 1, robotDirection 1, (fun _ : Obstacle => robotPosition 1),
      (1 : ℝ), (1 : ℝ), (1 : ℝ), (fun _ : Obstacle => obstacleVelocity)) ∈
      SetM.run (step 1 1 0 1 Set.univ (fun _ => 0)
        (robotPosition 0, robotDirection 0, (fun _ => obstacleStart), 0, 0, 1,
          (fun _ => obstacleVelocity))) := by
  unfold step
  apply run_bind _ _ (fun _ => obstacleVelocity) _ (obstacle_control_zero_updates _ _ _)
  apply run_bind _ _ ((1 : ℝ), (0 : ℝ), (1 : ℝ)) _ accelerating_control
  apply run_bind _ _ (robotPosition 1, robotDirection 1, (fun _ => robotPosition 1),
    (1 : ℝ), (1 : ℝ)) _ collision_dynamics
  exact Set.mem_singleton _

/-- A successful run with every obstacle colliding with a moving robot at time one. -/
theorem collision_run :
    ({ p := robotPosition 1, d := robotDirection 1,
       o := fun _ : Obstacle => robotPosition 1,
       s := 1, ω := 1, r := 1,
       v := fun _ : Obstacle => obstacleVelocity } : NobsResult) ∈
      SetM.run (dwnobs 1 1 0 1 Set.univ (fun _ => 0)
        (robotPosition 0) (robotDirection 0) (fun _ => obstacleStart)
        (fun _ => obstacleVelocity) 0 0 1) := by
  rw [program_eq_loop]
  apply run_bind _ _ (robotPosition 1, robotDirection 1, (fun _ => robotPosition 1),
    1, 1, 1, (fun _ => obstacleVelocity)) _
    (reach_run _ _ _ (reach_prepend _ _ _ _ collision_step (reach_refl _ _)))
  exact Set.mem_singleton _

/--
A successful run refutes the printed journal claim without initial obstacle-velocity
bounds. The corrected theorem is specified in `Challenge.lean` and proved in `Proof.lean`.
-/
theorem journal_claim_false : ¬(
    ∀ A b Ω ε (O : Set Obstacle) (V : Obstacle → ℝ)
      (p d : Vec2) (o v : Obstacle → Vec2) s ω r,
      (0 ≤ A ∧ 0 < b ∧ 0 ≤ Ω ∧ 0 < ε) → (∀ i ∈ O, 0 ≤ V i) →
      (s = 0 ∧ r ≠ 0 ∧ UnitDirection d) →
        ∀ res ∈ SetM.run (dwnobs A b Ω ε O V p d o v s ω r),
          res.s ≠ 0 → ∀ i ∈ O, 0 < infNorm (res.p - res.o i)) := by
  intro hclaim
  have h := hclaim 1 1 0 1 Set.univ (fun _ => 0)
    (robotPosition 0) (robotDirection 0) (fun _ => obstacleStart)
    (fun _ => obstacleVelocity) 0 0 1 (by norm_num) (by simp)
    (by norm_num [UnitDirection, robotDirection, e₀, e₁])
    _ collision_run (by norm_num) 0 (Set.mem_univ _)
  simp [infNorm] at h

end Theorem10
end IJRR17
