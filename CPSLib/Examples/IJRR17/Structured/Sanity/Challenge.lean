import CPSLib.Examples.IJRR17.Structured.Challenge

/-!
# Ground-Robot Obstacle Avoidance and Navigation (IJRR17): sanity claims of the hybrid models

The `Verified` claims of `Structured/Challenge.lean` say that runs keep the paper's safety
properties. They would also hold for a robot that never reaches its goal, or for controllers
whose tests do not matter. The claims here rule that out:
- The navigation models have a `CanReach` claim: whenever on a run, the robot can still go on to
  its goal, the waypoint region (Model 13) or the far side of the intersection (Model 14). The
  paper claims only that some run from the initial states reaches the goal; that follows by
  `HybridModel.CanReach.exists_run`.
- Every model has a `ControllerNeeded` claim, which the paper does not state: without its tests,
  the controller can break the safety property.
-/

open CPSLib

namespace IJRR17.Structured

noncomputable section

/-! ## Specifications -/

/-- The robot is past the near boundary of the waypoint region. -/
def PastNearBoundary (g Δg : ℝ) : Line → Prop
  | { pos, .. } => g - Δg < pos

/-- The robot is past the intersection. -/
def Crossed : Crossing → Prop
  | { pos, .. } => 0 < pos

/-! ## The controllers without their tests -/

/-- Model 1 without its clearance test: brake, remain stopped, or take any new curve with an
acceleration from `drive`, for any obstacle point. Nothing is measured. -/
def uncheckedController (b Ω : ℝ) (drive : SetM ℝ) (c : Command) (s : Scene) :
    SetM Command :=
  let { speed, ω, posObs, .. } := s
  -- Brake on the current curve.
  (do
    return { a := -b, ω, r := c.r, posObs })
    <|>
  -- Remain stopped, without turning.
  (do
    unless speed = 0 do abort
    return { a := 0, ω := 0, r := c.r, posObs })
    <|>
  -- Choose any acceleration from `drive`, any curve and any obstacle point.
  (do
    let a ← drive
    let ω ← chooseFrom {ω : ℝ | -Ω ≤ ω ∧ ω ≤ Ω}
    let r ← chooseFrom {r : ℝ | r ≠ 0 ∧ r * ω = speed}
    let posObs ← choose Vec2
    return { a, ω, r, posObs })

/-- Model 6 without its tests: a new curve may take any obstacle point, visible or not, whatever
the arc it leaves visible. -/
def orientationUnchecked (A b Ω : ℝ) (c : OrientationCommand) (s : OrientationScene) :
    SetM OrientationCommand :=
  let { speed, ω, posObs, β, .. } := s
  -- Brake on the current curve.
  (do
    return { a := -b, ω, r := c.r, posObs, β, visible := c.visible })
    <|>
  -- Remain stopped, without turning.
  (do
    unless speed = 0 do abort
    return { a := 0, ω := 0, r := c.r, posObs, β, visible := c.visible })
    <|>
  -- Choose any new curve and any obstacle point.
  (do
    let visible ← choose Bool
    let ω ← chooseFrom {ω : ℝ | -Ω ≤ ω ∧ ω ≤ Ω}
    let r ← chooseFrom {r : ℝ | r ≠ 0 ∧ r * ω = speed}
    let posObs ← choose Vec2
    return { a := A, ω, r, posObs, β := 0, visible })

/-- Model 12 without its clearance test. -/
def nobsUnchecked (A b Ω : ℝ) (c : NobsCommand)
    (s : Robot × (Obstacle → Vec2)) : SetM NobsCommand :=
  let ({ speed, ω, .. }, _) := s
  -- Brake on the current curve.
  (do
    return { a := -b, ω, r := c.r })
    <|>
  -- Remain stopped, without turning.
  (do
    unless speed = 0 do abort
    return { a := 0, ω := 0, r := c.r })
    <|>
  -- Choose any acceleration in `[-b, A]` and any curve.
  (do
    let a ← chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ A}
    let ω ← chooseFrom {ω : ℝ | -Ω ≤ ω ∧ ω ≤ Ω}
    let r ← chooseFrom {r : ℝ | r ≠ 0 ∧ r * ω = speed}
    return { a, ω, r })

/-- Any acceleration within the actuator's bounds `[-b, A]`: the controllers of Models 13 and 14
without their tests. -/
def anyAcceleration (A b : ℝ) : SetM ℝ :=
  chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ A}

/-! ## Navigation -/

/-- Journal Theorem 11 / archive "Theorem 11: Reach waypoint", liveness: whenever on a run, the
robot can still go on to the waypoint region. -/
theorem waypoint_canReach (A b g Δg Vg : ℝ) (ε : PosReal) (hBounds : WaypointBounds A b ε Δg Vg) :
    (waypoint A b g Δg Vg ε).CanReach
      (pre := fun x => BeforeWaypoint g Δg x.state)
      (condition := fun _ => True)
      (goal := fun x => PastNearBoundary g Δg x.state) := sorry

/-- Journal Theorem 12 / archive "Cross intersection", liveness: whenever on a run, the robot can
still go on to cross the intersection. -/
theorem intersection_canReach (A b Vmin : ℝ) (ε : PosReal) (hA : 0 < A) (hb : 0 < b)
    (hVmin : 0 < Vmin) :
    (intersection A b Vmin ε hA hb).CanReach
      (pre := fun x => BeforeCrossing Vmin x.state)
      (condition := fun _ => True)
      (goal := fun x => Crossed x.state) := sorry

/-! ## The tests are needed

Without its tests every controller can make a decision that breaks safety: the robot models
can take as obstacle point the place where the robot will be, and Models 13 and 14 can accelerate
past the waypoint region or into the obstacle. The claims compare each model with its controller
without the tests (`uncheckedController`, `orientationUnchecked`, `nobsUnchecked`,
`anyAcceleration`). Each claim makes the assumptions of the model's `Verified` claim. The robot
models (2--4 and 6--12) also assume `0 < A` and `0 ≤ Ω`, so that the robot can leave rest on a
new curve (Model 12's bounds already include `0 ≤ Ω`). Passive safety needs both: without the
tests, a robot that cannot accelerate (`A = 0`) never leaves rest, and one that cannot take a
new curve (`Ω < 0`) only brakes or stays. Static safety (Model 2) needs only `0 ≤ Ω`, since a new
curve may take the robot's own position as obstacle point. -/

/-- Without its clearance test, Model 2 can drive into the obstacle point. -/
theorem staticSafety_testNeeded (A b Ω : ℝ) (ε : PosReal) (hBounds : Bounds A b 0 ε)
    (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (staticSafety A b Ω ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => Separated x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s) := sorry

/-- Without its clearance test, Model 3 can drive into the obstacle point. -/
theorem passiveSafety_testNeeded (A b Vobs Ω : ℝ) (ε : PosReal) (hBounds : Bounds A b Vobs ε)
    (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (passiveSafety A b Vobs Ω ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s) := sorry

/-- Without its clearance test, Model 4 can drive into the obstacle point. -/
theorem passiveFriendlySafety_testNeeded (A b bObs τ Vobs Ω : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hτ : 0 ≤ τ) (hbObs : 0 < bObs) (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (passiveFriendlySafety A b bObs τ Vobs Ω ε).ControllerNeeded
      (pre := fun x => FriendlyInitial bObs τ Vobs x.state)
      (post := fun x => PassiveFriendlySafe bObs τ Vobs ε x.context.vObs x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s) := sorry

/-- Without its tests, Model 6 can drive into a visible obstacle point. -/
theorem passiveOrientationSafety_testNeeded (A b Vobs Ω γ : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hγ : 0 < γ) (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (passiveOrientationSafety A b Vobs Ω γ ε).ControllerNeeded
      (pre := fun x => OrientationInitial x.state ∧ x.command.r ≠ 0)
      (post := fun x => OrientationSafe γ x.command.visible x.state)
      (relaxed := fun _ c s _ => orientationUnchecked A b Ω c s) := sorry

/-- Without its clearance test, Model 7 can drive into the obstacle point. -/
theorem actualAcceleration_testNeeded (A b Vobs Ω : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (actualAcceleration A b Vobs Ω ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state)
      (relaxed := fun _ c s _ =>
        uncheckedController b Ω (chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ A}) c s) := sorry

/-- Without its clearance test, Model 8 can drive into the obstacle point. -/
theorem locationUncertainty_testNeeded (A b Vobs Ω Δp : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hΔp : 0 ≤ Δp) (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (locationUncertainty A b Vobs Ω Δp ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s) := sorry

/-- Without its clearance test, Model 9 can drive into the obstacle point. -/
theorem actuatorUncertainty_testNeeded (A b Vobs Ω Δa : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hΔa : 0 < Δa) (hΔa1 : Δa ≤ 1) (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (actuatorUncertainty A b Vobs Ω Δa ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s) := sorry

/-- Without its clearance test, Model 10 can drive into the obstacle point. -/
theorem velocityUncertainty_testNeeded (A b Vobs Ω Δs : ℝ) (ε : PosReal)
    (hBounds : Bounds A b Vobs ε) (hΔs : 0 ≤ Δs) (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (velocityUncertainty A b Vobs Ω Δs ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s) := sorry

/-- Without its clearance test, Model 11 can drive into the obstacle point. -/
theorem asynchronous_testNeeded (A b Vobs Ω : ℝ) (ε : PosReal) (hBounds : Bounds A b Vobs ε)
    (hA : 0 < A) (hΩ : 0 ≤ Ω) :
    (asynchronous A b Vobs Ω ε).ControllerNeeded
      (pre := fun x => Initial x.state)
      (post := fun x => PassiveSafe x.state)
      (relaxed := fun _ c s _ => uncheckedController b Ω (pure A) c s) := sorry

/-- Without its clearance test, Model 12 can drive into a tracked obstacle. -/
theorem multipleObstacles_testNeeded (A b Ω : ℝ) (ε : PosReal) (obsIds : Set Obstacle)
    (Vobs : Obstacle → ℝ) (hBounds : 0 ≤ A ∧ 0 < b ∧ 0 ≤ Ω) (hVobs : ∀ i ∈ obsIds, 0 ≤ Vobs i)
    (hTracked : obsIds.Nonempty) (hA : 0 < A) :
    (multipleObstacles A b Ω ε obsIds Vobs).ControllerNeeded
      (pre := fun x =>
        NobsInitial x.state ∧ x.command.r ≠ 0 ∧ VelocitiesBounded obsIds Vobs x.context)
      (post := fun x => NobsSafe obsIds x.state)
      (relaxed := fun _ c s _ => nobsUnchecked A b Ω c s) := sorry

/-- Without its tests, Model 13 can drive past the waypoint region. -/
theorem waypoint_testNeeded (A b g Δg Vg : ℝ) (ε : PosReal) (hBounds : WaypointBounds A b ε Δg Vg) :
    (waypoint A b g Δg Vg ε).ControllerNeeded
      (pre := fun x => BeforeWaypoint g Δg x.state)
      (post := fun x => BeforeFarBoundary g Δg x.state)
      (relaxed := fun _ _ _ _ => anyAcceleration A b) := sorry

/-- Without its tests, Model 14 can drive into the obstacle at the intersection. -/
theorem intersection_testNeeded (A b Vmin : ℝ) (ε : PosReal) (hA : 0 < A) (hb : 0 < b)
    (hVmin : 0 < Vmin) :
    (intersection A b Vmin ε hA hb).ControllerNeeded
      (pre := fun x => BeforeCrossing Vmin x.state)
      (post := fun x => NoCollision x.state)
      (relaxed := fun _ _ _ _ => anyAcceleration A b) := sorry

end

end IJRR17.Structured
