import CPSLib.Stdlib.Models

/-! The default proofs of the obligations of a model, on controllers, environments and regions of
shapes that the case studies do not have:
- `controller_total`: the controller always has an answer.
- `environment_stays`: the environment can leave the context as it is.
- `regions_cover`: the regions of every event of an `EventTriggeredModel` cover the domain.

Each test of the first two states the goal of the field and proves it with the tactic that is the
field's default. The covering tests are models that leave the field to its default.
Run with `lake build CPSLib.Tests`. -/

namespace CPSLib.Tests.ModelObligations

open CPSLib

noncomputable section

/-! ### `controller_total` -/

/-- An upper bound only: the bound is an answer. -/
example (A : ℝ) : ∀ (_c : ℝ) (_s : ℝ × ℝ) (_t : ℝ), (SetM.run (do
    let a ← choose ℝ
    unless a ≤ A do abort
    return a)).Nonempty := by
  controller_total

/-- One lower and two upper bounds. -/
example (b A V : ℝ) (hA : -b ≤ A) (hV : -b ≤ V) : ∀ (_c : ℝ) (_s : ℝ × ℝ) (_t : ℝ),
    (SetM.run (chooseFrom {a : ℝ | -b ≤ a ∧ a ≤ V ∧ a ≤ A})).Nonempty := by
  controller_total

/-- The first test fixes the value, the second one checks it. The state is a pattern. -/
example (A : ℝ) (hA : 0 ≤ A) : ∀ (_c : ℝ) (s : ℝ × ℝ) (_t : ℝ),
    (SetM.run ((fun ((_, v) : ℝ × ℝ) => do
      let a ← choose ℝ
      unless 0 ≤ a ∧ a ≤ A do abort
      unless v + a ≤ v + A do abort
      return a) s)).Nonempty := by
  controller_total

/-- An equation fixes the value. -/
example : ∀ (_c : ℝ) (s : ℝ × ℝ) (_t : ℝ), (SetM.run (do
    let a ← choose ℝ
    unless a = 2 * s.2 do abort
    return a)).Nonempty := by
  controller_total

/-- A choice between a branch that cannot run and one that can. -/
example (v : ℝ) : ∀ (_c : ℝ) (_s : ℝ × ℝ) (_t : ℝ), (SetM.run (
    (do
      unless v = 0 do abort
      return (0 : ℝ))
      <|>
    (do
      let a ← choose ℝ
      unless a ≤ -1 do abort
      return a))).Nonempty := by
  controller_total

/-- A Boolean choice whose `true` branch is the one that runs. -/
example : ∀ (_c : ℝ) (_s : ℝ × ℝ) (_t : ℝ), (SetM.run (do
    let go ← choose Bool
    if go then return (1 : ℝ) else abort)).Nonempty := by
  controller_total

inductive Gear | low | mid | high

/-- A choice from an enumeration, where only a later value runs. -/
example : ∀ (_c : ℝ) (_s : ℝ × ℝ) (_t : ℝ), (SetM.run (do
    let gear ← choose Gear
    match gear with
    | .low => abort
    | .mid => return (2 : ℝ)
    | .high => return 3)).Nonempty := by
  controller_total

/-- A controller that another controller has to allow. -/
def allowed (lo hi : ℝ) : SetM ℝ := do
  let u ← choose ℝ
  unless lo ≤ u ∧ u ≤ hi do abort
  return u

/-- A loop in which every item gets a value that a second controller allows. -/
example (lo hi : ℝ) (h : lo ≤ hi) (items : List ℕ) : ∀ (_c : ℝ) (_s : ℝ × ℝ) (_t : ℝ),
    (SetM.run (do
      let mut total := 0
      for _ in items do
        let u ← choose ℝ
        ensure (u ∈ SetM.run (allowed lo hi))
        total := total + u
      return total)).Nonempty := by
  controller_total

/-- Two chosen values in order, and a third between them. -/
example : ∀ (_c : ℝ) (_s : ℝ × ℝ) (_t : ℝ), (SetM.run (do
    let lo ← choose ℝ
    let hi ← choose ℝ
    unless lo ≤ hi do abort
    chooseFrom {x : ℝ | lo ≤ x ∧ x ≤ hi})).Nonempty := by
  controller_total

/-! ### `environment_stays` -/

/-- The environment adds an obstacle, or adds none. -/
example : ∀ (k : Finset ℕ) (_s : ℝ), k ∈ SetM.run (
    (do
      let obstacle ← choose ℕ
      return insert obstacle k)
      <|>
    pure k) := by
  environment_stays

/-- A repetition of a change: zero times. -/
example : ∀ (k : ℕ) (_s : ℝ), k ∈ SetM.run (loop (fun k => pure (k + 1)) k) := by
  environment_stays

/-- A new context from a set that contains the old one. -/
example (P : ℕ → ℝ → Prop) : ∀ (k : ℕ) (s : ℝ),
    k ∈ SetM.run (chooseFrom {k' | k' = k ∨ P k' s}) := by
  environment_stays

/-- A test of the plant state selects what the environment may do. -/
example : ∀ (k : ℕ) (s : ℝ),
    k ∈ SetM.run (if s ≤ 0 then pure k else (pure (k + 1) <|> pure k)) := by
  environment_stays

/-- One component of the context is chosen again, near its old value: the old value. -/
example (V : ℝ) (hV : 0 ≤ V) : ∀ (k : ℝ × ℝ) (_s : ℝ), k ∈ SetM.run (do
    let w ← chooseFrom {w : ℝ | k.2 - V ≤ w ∧ w ≤ k.2 + V}
    return (k.1, w)) := by
  environment_stays

/-- Every item may be kept or removed: all are kept. -/
example (items : List ℕ) : ∀ (k : Finset ℕ) (_s : ℝ), k ∈ SetM.run (do
    let mut k := k
    for i in items do
      let keep ← choose Bool
      unless keep do
        k := k.erase i
    return k) := by
  environment_stays

/-! ### `regions_cover` -/

/-- A tank whose context is a level. -/
def tank : Plant ℝ (ℝ × ℝ) ℝ ((ℝ × ℝ) → (ℝ × ℝ)) where
  dynamics _ u := fun (_, y) => (y, u)
  domain _ := fun (x, _) => x ≤ 10

inductive Quadrant | sw | se | nw | ne

/-- Four regions in two variables, around a corner that the context sets. -/
def quadrants : EventTriggeredModel tank (fun _ : Unit => Quadrant) where
  regions
    | _, .sw => fun k (x, y) => x ≤ k ∧ y ≤ 0
    | _, .se => fun k (x, y) => k ≤ x ∧ y ≤ 0
    | _, .nw => fun k (x, y) => x ≤ k ∧ 0 ≤ y
    | _, .ne => fun k (x, y) => k ≤ x ∧ 0 ≤ y
  controller _ _ _ _ := pure 0

/-- Two regions that cover the plant's domain, not the whole state space. -/
def withinDomain : EventTriggeredModel tank (fun _ : Unit => Bool) where
  regions
    | _, true => fun _ (x, _) => x ≤ 5
    | _, false => fun _ (x, _) => 5 ≤ x ∧ x ≤ 10
  controller _ _ _ _ := pure 0

/-- A boundary that is not linear. -/
def parabola : EventTriggeredModel tank (fun _ : Unit => Bool) where
  regions
    | _, true => fun _ (x, y) => y ≤ x ^ 2
    | _, false => fun _ (x, y) => x ^ 2 ≤ y
  controller _ _ _ _ := pure 0

inductive Sensor | level | flow
  deriving Inhabited

/-- The regions of each sensor: three bands of the level, two of the flow. -/
abbrev Band : Sensor → Type
  | .level => Gear
  | .flow => Bool

/-- Events with different regions, the bands of one of them set by the context. -/
def sensors : EventTriggeredModel tank Band where
  regions
    | .level, .low => fun k (x, _) => x ≤ k
    | .level, .mid => fun k (x, _) => k ≤ x ∧ x ≤ k + 1
    | .level, .high => fun k (x, _) => k + 1 ≤ x
    | .flow, true => fun _ (_, y) => y ≤ 0
    | .flow, false => fun _ (_, y) => 0 ≤ y
  controller _ _ _ _ := pure 0

end

end CPSLib.Tests.ModelObligations
