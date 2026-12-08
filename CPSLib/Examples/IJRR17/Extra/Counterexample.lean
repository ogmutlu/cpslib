import CPSLib.Examples.IJRR17.Direct.Proof

/-!
# Counterexample to the Printed Journal Theorem 10

Model 12 permits zero obstacle-control updates, so an initially unbounded obstacle velocity can survive
the controller. The concrete trajectory below checks that obstruction against
the current quantified dynamics, using the shared robot motion equations.
-/

open CPSLib Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true

namespace IJRR17.Direct
namespace Theorem10

noncomputable def e₀ : Vec2 := !₂[1, 0]
noncomputable def e₁ : Vec2 := !₂[0, 1]

noncomputable def robotPosition (t : ℝ) : Vec2 :=
  Real.sin (t ^ 2 / 2) • e₀ + (1 - Real.cos (t ^ 2 / 2)) • e₁

noncomputable def robotDirection (t : ℝ) : Vec2 :=
  Real.cos (t ^ 2 / 2) • e₀ + Real.sin (t ^ 2 / 2) • e₁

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
  have h := (hangle.sin.smul_const e₀).add (((hasDerivAt_const t (1 : ℝ)).sub hangle.cos).smul_const e₁)
  apply h.congr_deriv
  ext i
  fin_cases i <;> simp [robotDirection, e₀, e₁] <;> ring

theorem direction_derivative (t : ℝ) :
    HasDerivAt robotDirection (t • perp (robotDirection t)) t := by
  have hangle : HasDerivAt (fun τ : ℝ => τ ^ 2 / 2) t t := by
    convert ((hasDerivAt_id t).pow 2).div_const 2 using 1
    · rfl
    · dsimp
      ring
  have h := (hangle.cos.smul_const e₀).add (hangle.sin.smul_const e₁)
  apply h.congr_deriv
  ext i
  fin_cases i <;> simp [robotDirection, e₀, e₁, perp] <;> ring

theorem collision_evolution :
    ((robotPosition 1, robotDirection 1, (1 : ℝ), (1 : ℝ)),
      (fun _ : Obstacle => robotPosition 1), (1 : ℝ)) ∈
      SetM.run (evolve
        (robotMotionODE 1 1, obstaclesQODE Set.univ (fun _ => obstacleVelocity), timeODE)
        (nobsDomain 1)
        ((robotPosition 0, robotDirection 0, 0, 0), (fun _ => obstacleStart), 0)) := by
  have hevol : IsEvolution
      (fun t => ((robotPosition t, robotDirection t, t, t),
        (fun _ : Obstacle => obstaclePosition t), t))
      (Evolvable.denotation
        (robotMotionODE 1 1, obstaclesQODE Set.univ (fun _ => obstacleVelocity), timeODE))
      (nobsDomain 1)
      ((robotPosition 0, robotDirection 0, 0, 0), (fun _ => obstacleStart), 0) 1 := by
    constructor
    · simp [obstaclePosition]
    · constructor
      · intro t ht
        exact ⟨ht.1, ht.2⟩
      · constructor
        · intro t ht
          simpa [robotMotionODE] using
            ((position_derivative t).prodMk ((direction_derivative t).prodMk
              ((hasDerivAt_id t).prodMk (hasDerivAt_id t)))).hasDerivWithinAt
              (s := Set.Icc 0 1)
        · constructor
          · intro t ht i hi
            simpa [obstaclesQODE, obstaclePosition] using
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
    (v : Obstacle → Vec2) : v ∈ SetM.run (ctrl_obstacles O V v) := by
  unfold ctrl_obstacles
  apply mem_run_bind_of (x := 0) (Set.mem_univ _)
  simp [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]

theorem accelerating_control :
    ((1 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ SetM.run
      (ctrl_robotNobs 1 1 0 1 Set.univ (fun _ => 0)
        (robotPosition 0) (fun _ => obstacleStart) 0 0 1) := by
  apply Or.inr
  apply Or.inr
  apply mem_run_bind_of (x := 1) (driveActual_mem 1 1 1 (by norm_num) le_rfl)
  apply mem_run_bind_of (x := (0 : ℝ)) (by exact ⟨by norm_num, le_rfl⟩)
  apply mem_run_bind_of (x := (1 : ℝ)) (by exact ⟨by norm_num, by norm_num⟩)
  apply mem_run_bind_of (x := ()) ?_
  · exact Set.mem_singleton _
  · change ∀ i : Obstacle, i ∈ Set.univ →
      actualMargin 1 0 1 0 1 < infNorm (robotPosition 0 - obstacleStart)
    norm_num [actualMargin, stoppingMargin, stopDist, infNorm,
      robotPosition, obstacleStart, e₀, e₁]

/-- A successful run with every obstacle colliding with a moving robot at time one. -/
theorem collision_run :
    ({ robot := { pos := robotPosition 1, dir := robotDirection 1, speed := 1, ω := 1 },
       posObs := fun _ : Obstacle => robotPosition 1,
       vObs := fun _ : Obstacle => obstacleVelocity, r := 1 } : NobsResult) ∈
      SetM.run (dynamicWindowNobs 1 1 0 1 Set.univ (fun _ => 0)
        ⟨robotPosition 0, robotDirection 0, 0, 0⟩ (fun _ => obstacleStart)
        (fun _ => obstacleVelocity) 1) := by
  unfold dynamicWindowNobs
  apply mem_run_bind_of (x := (1 : ℕ)) (Set.mem_univ _)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  norm_num only [List.range', List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  apply mem_run_bind_of (x := fun _ => obstacleVelocity) (obstacle_control_zero_updates _ _ _)
  apply mem_run_bind_of (x := ((1 : ℝ), (0 : ℝ), (1 : ℝ))) accelerating_control
  exact mem_run_bind_of collision_evolution (Set.mem_singleton _)

/--
A successful run refutes the printed journal claim without initial obstacle-velocity
bounds. The corrected theorem is specified in `../Challenge.lean` and proved in `../Proof.lean`.
-/
theorem journal_claim_false : ¬(
    ∀ A b Ω ε (O : Set Obstacle) (V : Obstacle → ℝ)
      (robot : Robot) (o v : Obstacle → Vec2) r,
      (0 ≤ A ∧ 0 < b ∧ 0 ≤ Ω ∧ 0 < ε) → (∀ i ∈ O, 0 ≤ V i) →
      (robot.speed = 0 ∧ r ≠ 0 ∧ UnitDirection robot.dir) →
        ∀ res ∈ SetM.run (dynamicWindowNobs A b Ω ε O V robot o v r),
          res.robot.speed ≠ 0 → ∀ i ∈ O, 0 < infNorm (res.robot.pos - res.posObs i)) := by
  intro hclaim
  have h := hclaim 1 1 0 1 Set.univ (fun _ => 0)
    ⟨robotPosition 0, robotDirection 0, 0, 0⟩ (fun _ => obstacleStart)
    (fun _ => obstacleVelocity) 1 (by norm_num) (by simp)
    ⟨rfl, one_ne_zero,
      (unitDirection_iff _).mpr (by norm_num [UnitDirectionSq, robotDirection, e₀, e₁])⟩
    _ collision_run (by norm_num) 0 (Set.mem_univ _)
  simp [infNorm] at h

end Theorem10
end IJRR17.Direct
