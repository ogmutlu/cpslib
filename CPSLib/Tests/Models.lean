import CPSLib.Tactic.ShowHP

/-! One model of every kind, with the closedness and coverage proofs left to the defaults where
they are automatic, and `#show_hp` for each. -/

namespace CPSLib.Tests.Models

open CPSLib

-- As in the lakefile, so that the expected messages match under `lake env lean` too.
set_option linter.style.setOption false
set_option pp.unicode.fun true

-- Flows, and so models, are noncomputable, as in the examples.
noncomputable section

/-- A cart on a line: position and velocity, driven by an acceleration. -/
def cart : Plant Unit (ℝ × ℝ) ℝ ((ℝ × ℝ) → (ℝ × ℝ)) where
  dynamics _ a := fun (_, v) => (v, a)
  domain _ := fun (_, v) => 0 ≤ v

/-- The same cart with an open domain. -/
def openCart : Plant Unit (ℝ × ℝ) ℝ ((ℝ × ℝ) → (ℝ × ℝ)) where
  dynamics _ a := fun (_, v) => (v, a)
  domain _ := fun (_, v) => 0 < v

/-! ### Simple time-triggered -/

/-- A decision at least every second. -/
def everySecond : SimpleTimeTriggeredModel cart where
  period := ⟨1, one_pos⟩
  controller _ _ _ _ := pure 0

/--
info: fun (x : Config Unit ℝ (ℝ × ℝ)) => do
  let (model, plant) := (everySecond, cart)
  let mut (k, c, s, t) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s t
    let (s', d) ←
      evolve (ode := (plant.dynamics k c, timeODE)) (domain := fun (s, d) => d ≤ (model.period : ℝ) ∧ plant.domain k s)
          (s, 0)
    s := s'
    t := t + d
  return ⟨k, c, s, t⟩
-/
#guard_msgs in
#show_hp everySecond

-- An open domain is rejected.
/--
error: could not synthesize default value for field 'closed' of 'CPSLib.SimpleTimeTriggeredModel' using tactics
---
error: unsolved goals
case hQ
i✝ k✝ : Unit
c✝ : ℝ
⊢ IsClosed {s | 0 < s.1.2}
-/
#guard_msgs in
def openTimed : SimpleTimeTriggeredModel openCart where
  period := ⟨1, one_pos⟩
  controller _ _ _ _ := pure 0

/-! ### Event-triggered -/

def wall : ℝ × ℝ → Prop := fun (x, _) => x ≤ 0

/-- All proofs by the defaults. -/
def walled : SimpleEventTriggeredModel cart where
  event _ := wall
  controller _ _ _ _ := pure 0

/--
info: fun (x : Config Unit ℝ (ℝ × ℝ)) => do
  let (model, plant) := (walled, cart)
  let mut (k, c, s, t) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s t
    let (s', d) ←
      evolve (ode := (plant.dynamics k c, timeODE)) (domain := fun (s, _) => model.event k s ∧ plant.domain k s)
            (s, 0) <|>
          evolve (ode := (plant.dynamics k c, timeODE)) (domain := fun (s, _) => model.outside k s ∧ plant.domain k s)
            (s, 0)
    s := s'
    t := t + d
  return ⟨k, c, s, t⟩
-/
#guard_msgs in
#show_hp walled

/-- Zones of the line, closed by cases on the zone; coverage by hand. -/
inductive Zone | low | gate | high

def zones : Zone → Unit → ℝ → ℝ × ℝ → Prop
  | .low, _, _ => fun (x, _) => x ≤ 0
  | .gate, _, _ => fun (x, _) => 0 ≤ x ∧ x ≤ 6
  | .high, _, _ => fun (x, _) => 6 ≤ x

def zoned : EventTriggeredModel cart Zone where
  regions := zones
  covers_whole _ c := fun (x, _) _ => by
    by_cases h0 : x ≤ 0
    · exact ⟨.low, c, h0⟩
    by_cases h6 : x ≤ 6
    · exact ⟨.gate, c, by simp only [zones]; constructor <;> linarith⟩
    · exact ⟨.high, c, by simp only [zones]; linarith⟩
  controller _ _ _ _ := pure 0

/--
info: fun (x : Config Unit ℝ (ℝ × ℝ)) => do
  let (model, plant) := (zoned, cart)
  let mut (k, c, s, t) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s t
    let (s', d) ←
      do
        let i ← choose Zone
        evolve (ode := (plant.dynamics k c, timeODE)) (domain := fun (s, _) => model.regions i k c s ∧ plant.domain k s)
            (s, 0)
    s := s'
    t := t + d
  return ⟨k, c, s, t⟩
-/
#guard_msgs in
#show_hp zoned

/-! ### State-dependent switching -/

inductive Side | left | right

def sides : Side → ℝ × ℝ → Prop
  | .left => fun (x, _) => x ≤ 0
  | .right => fun (x, _) => 0 ≤ x

/-- A cart pushed towards the origin from either side; the command picks the side. -/
def towardsOrigin : Plant Unit (ℝ × ℝ) Side ((ℝ × ℝ) → (ℝ × ℝ)) where
  dynamics _ p := match p with
    | .left => fun (_, v) => (v, 1)
    | .right => fun (_, v) => (v, -1)

/-- One region, read from the command; closedness by the default, side by side; the controller
keeps the side or switches to one whose region holds; coverage by hand. -/
def bySide : EventTriggeredModel towardsOrigin Unit where
  regions _ _ p := sides p
  covers_whole _ _ := fun (x, _) _ =>
    (le_total x 0).elim (⟨(), .left, ·⟩) (⟨(), .right, ·⟩)
  controller _ p s _ := chooseFrom {p' | p' = p ∨ sides p' s}
  controller_total _ p _ _ := ⟨p, Or.inl rfl⟩

/--
info: fun (x : Config Unit Side (ℝ × ℝ)) => do
  let (model, plant) := (bySide, towardsOrigin)
  let mut (k, c, s, t) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s t
    let (s', d) ← evolve (ode := (plant.dynamics k c, timeODE)) (domain := fun (s, _) => model.regions () k c s) (s, 0)
    s := s'
    t := t + d
  return ⟨k, c, s, t⟩
-/
#guard_msgs in
#show_hp bySide

/-! ### Time-dependent switching -/

/--
info: fun (f : ℕ → ℝ → ℝ) (next : ℕ → ℕ) (ζ : ℕ → PosReal) (x : Config Unit (Switched.Switch ℕ) ℝ) => do
  let (model, plant) := (Switched.periodic f next ζ, Switched.commanded f)
  let mut (k, c, s, t) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s t
    let (s', d) ←
      evolve (ode := (plant.dynamics k c, timeODE)) (domain := fun (s, d) => model.timeConstraint k c d) (s, 0)
    s := s'
    t := t + d
  return ⟨k, c, s, t⟩
-/
#guard_msgs in
#show_hp fun (f : ℕ → ℝ → ℝ) (next : ℕ → ℕ) (ζ : ℕ → PosReal) =>
  Switched.periodic (S := ℝ) f next ζ

/-! ### A jump the controller chooses -/

/-- A cart whose command is an acceleration and, optionally, a new position. -/
def jumpCart : Plant Unit (ℝ × ℝ) (ℝ × Option ℝ) ((ℝ × ℝ) → (ℝ × ℝ)) where
  dynamics _ c := fun (_, v) => (v, c.1)
  domain _ := fun (_, v) => 0 ≤ v

/-- The controller keeps the position or chooses a new one, and the reset applies the choice: it
reads the command of this cycle. -/
def relocating : SimpleTimeTriggeredModel jumpCart where
  period := ⟨1, one_pos⟩
  controller _ _ _ _ :=
    (pure (0, none)) <|> (do
      let x ← choose ℝ
      return (0, some x))
  reset _ c := fun (x, v) => (c.2.getD x, v)

/--
info: fun (x : Config Unit (ℝ × Option ℝ) (ℝ × ℝ)) => do
  let (model, plant) := (relocating, jumpCart)
  let mut (k, c, s, t) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s t
    s := model.reset k c s
    let (s', d) ←
      evolve (ode := (plant.dynamics k c, timeODE)) (domain := fun (s, d) => d ≤ (model.period : ℝ) ∧ plant.domain k s)
          (s, 0)
    s := s'
    t := t + d
  return ⟨k, c, s, t⟩
-/
#guard_msgs in
#show_hp relocating

end

end CPSLib.Tests.Models
