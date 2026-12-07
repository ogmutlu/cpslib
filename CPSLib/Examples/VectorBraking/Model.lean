import CPSLib.Core.ODE
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Braking in a real vector space: the model

Example from (https://lfcps.org/course/lfcps20/projects/akabra_cslamber.pdf)

A vehicle has a position vector `x` in a real inner product space of any dimension and a
scalar speed `v`. The origin is a point the vehicle must avoid, and `B` is its constant braking
strength. Each loop iteration chooses a unit direction `d` and brakes along it. The direction
stays fixed during a continuous phase and may change between phases.

The challenge and the proof both import this file, so they state their theorem about the same
program.
-/

noncomputable section

open CPSLib

namespace VectorBraking

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Braking along the direction `d`: `x' = v • d`, `v' = -B`. -/
@[simp] def brake (d : V) (B : ℝ) : V × ℝ → V × ℝ
  | (_x, v) => (v • d, -B)

/-- The vehicle does not move backwards. -/
@[simp] def domain : V × ℝ → Prop
  | (_x, v) => 0 ≤ v

/-- Any finite number of cycles: choose a unit direction `d`, then brake along it for some
time. Returns the final position. -/
def prog (B v : ℝ) (x : V) := do
  let mut (x, v) := (x, v)
  let n ← choose ℕ
  for _ in [:n] do
    let d ← choose {d : V // ‖d‖ = 1}
    (x, v) ← evolve (brake (d : V) B) domain (x, v)
  return x

end VectorBraking
