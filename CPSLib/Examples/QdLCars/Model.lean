import CPSLib.Core.QODE

/-!
# A growing collection of cars: the model

Example from https://symbolaris.com/pub/QdL.pdf

Cars move along a line, with natural numbers as identifiers. The finite set `active` records
which cars are present, and `x i`, `v i` and `a i` give the position, velocity and
acceleration of car `i`. Each loop iteration creates a new car, which must be ordered with
respect to every car already present, and then all active cars move.

The challenge and the proof both import this file, so they state their theorem about the same
program.
-/

noncomputable section

open CPSLib

namespace QdLCars

/-- Cars are identified by natural numbers. -/
abbrev Car := Nat

/-- Position, velocity and acceleration of every car. -/
abbrev State := (Car → ℝ) × (Car → ℝ) × (Car → ℝ)

/-- What the program returns: the cars present at the end and their positions. -/
structure Result where
  active : Finset Car
  x : Car → ℝ

/-- The motion of the active cars: `x' = v`, `v' = a`, `a' = 0`. -/
@[simp] def motion (active : Finset Car) : Set Car × (State → State) :=
  (active, fun (_x, v, a) => (v, a, 0))

/-- The motion has no evolution domain constraint. -/
@[simp] def domain (_ : State) : Prop := True

/-- Car `i` is behind car `j` and is neither faster nor accelerating more. -/
@[reducible] def Ordered (x v a : Car → ℝ) (i j : Car) : Prop :=
  x i < x j ∧ v i ≤ v j ∧ a i ≤ a j

/-- Any finite number of cycles: a new car `i` appears, ordered with respect to every other
active car, and then the active cars move for some time. Returns the active cars and their
positions. -/
def prog (active : Finset Car) (x v a : Car → ℝ) : SetM Result := do
  let mut active := active
  let mut (x, v, a) := (x, v, a)
  let n ← choose ℕ
  for _ in [:n] do
    let i ← chooseFrom {i | i ∉ active}
    active := insert i active
    unless (∀ j ∈ active, i ≠ j →
            Ordered x v a i j ∨ Ordered x v a j i) do abort
    (x, v, a) ← evolve (motion active) domain (x, v, a)
  return { active, x }

end QdLCars
