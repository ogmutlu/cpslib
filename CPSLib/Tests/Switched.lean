import CPSLib.Tactic.ShowHP

/-! `SwitchedModel` for switching by the environment and by the controller: the closedness
default, the required coverage, and `#show_hp` for both. -/

namespace CPSLib.Tests.Switched

open CPSLib

-- As in the lakefile, so that the expected messages match under `lake env lean` too.
set_option linter.style.setOption false
set_option pp.unicode.fun true

-- Flows, and so models, are noncomputable, as in the examples.
noncomputable section

/-! ### Switching by the environment -/

inductive Side | left | right

def sides : Side → ℝ × ℝ → Prop
  | .left => fun (x, _) => x ≤ 0
  | .right => fun (x, _) => 0 ≤ x

/-- A cart pushed towards the origin from either side. -/
def towardsOrigin : Plant Side (ℝ × ℝ) Unit ((ℝ × ℝ) → (ℝ × ℝ)) where
  dynamics k _ := match k with
    | .left => fun (_, v) => (v, 1)
    | .right => fun (_, v) => (v, -1)
  domain := sides

/-- Closedness by the default, mode by mode; coverage by hand. -/
def bySide : SwitchedModel towardsOrigin where
  covers_whole := fun (x, _) => (le_total x 0).elim (⟨.left, ·⟩) (⟨.right, ·⟩)
  controller _ _ _ _ := pure ()

/-- error: Fields missing: `covers_whole` -/
#guard_msgs in
def uncovered : SwitchedModel towardsOrigin where
  controller _ _ _ _ := pure ()

/--
info: fun (x : Config Side Unit (ℝ × ℝ)) => do
  let (model, plant) := (bySide, towardsOrigin)
  let mut (k, c, s, t) := (x.mode, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    k ← model.environment k s
    c ← model.controller k c s t
    let (s', d) ← evolve (ode := (plant.dynamics k c, timeODE)) (domain := fun (s, _) => plant.domain k s) (s, 0)
    s := s'
    t := t + d
  return ⟨k, c, s, t⟩
-/
#guard_msgs in
#show_hp bySide

/-! ### Switching by the controller -/

/--
info: fun (f : ℕ → ℝ → ℝ) (next : ℕ → ℕ) (ζ : ℕ → PosReal) (x : Config Unit (Switched.Switch ℕ) ℝ) => do
  let (model, plant) := (Switched.periodic f next ζ, Switched.commanded f)
  let mut (k, c, s, t) := (x.mode, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s t
    let (s', d) ←
      evolve (ode := (plant.dynamics k c, timeODE)) (domain := fun (s, d) => model.constraint k c s d) (s, 0)
    s := s'
    t := t + d
  return ⟨k, c, s, t⟩
-/
#guard_msgs in
#show_hp fun (f : ℕ → ℝ → ℝ) (next : ℕ → ℕ) (ζ : ℕ → PosReal) =>
  Switched.periodic (S := ℝ) f next ζ

end

end CPSLib.Tests.Switched
