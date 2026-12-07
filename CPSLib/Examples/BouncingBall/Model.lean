import CPSLib.Core.ODE

/-!
# Aerodynamic Bouncing Ball: the model

An example from the [LFCPS book](https://doi.org/10.1007/978-3-319-63588-0). A ball with
height `x` and vertical velocity `v` falls under gravity `g` with air resistance `r`, and
bounces off the ground with damping factor `c`. Upward and downward motion are separate ODEs,
since air resistance acts against the direction of the velocity.

The challenge and the proof both import this file, so they state their theorem about the same
program.
-/

noncomputable section

open CPSLib

namespace BouncingBall

/-- Upward motion: `x' = v`, `v' = -g - r * v ^ 2`. -/
@[simp] def up (g r : ℝ) : ℝ × ℝ → ℝ × ℝ
  | (_x, v) => (v, -g - r * v ^ 2)

/-- The ball is above the ground and moves up. -/
@[simp] def upDomain : ℝ × ℝ → Prop
  | (x, v) => 0 ≤ x ∧ 0 ≤ v

/-- Downward motion: `x' = v`, `v' = -g + r * v ^ 2`. -/
@[simp] def down (g r : ℝ) : ℝ × ℝ → ℝ × ℝ
  | (_x, v) => (v, -g + r * v ^ 2)

/-- The ball is above the ground and moves down. -/
@[simp] def downDomain : ℝ × ℝ → Prop
  | (x, v) => 0 ≤ x ∧ v ≤ 0

/-- Any finite number of cycles: on the ground the velocity is reversed and damped by `c`, then
the ball moves up or down for some time. Returns the final height. -/
def prog (g c r x v : ℝ) := do
  let mut (x, v) := (x, v)
  let n ← choose ℕ
  for _ in [:n] do
    if x = 0 then
      v := -c * v
    (x, v) ← (evolve (up g r) upDomain ∪
              evolve (down g r) downDomain) (x, v)
  return x

end BouncingBall
