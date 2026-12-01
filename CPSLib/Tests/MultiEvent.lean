import CPSLib.Tactic.ShowHP

/-! `MultiEventModel` and `EventModel` as its two-region case: the closedness and coverage
defaults, the guard on the regions of an `EventModel`, and `#show_hp` for both kinds. -/

namespace CPSLib.Tests.MultiEvent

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

/-! ### Several regions -/

/-- Zones of the line. Neighbouring zones meet at one point, so the controller is called at every
crossing. -/
inductive Zone | low | gate | free | high

def zones : Zone → Unit → ℝ × ℝ → Prop
  | .low, _ => fun (x, _) => x ≤ 0
  | .gate, _ => fun (x, _) => 0 ≤ x ∧ x ≤ 6
  | .free, _ => fun (x, _) => 6 ≤ x ∧ x ≤ 10
  | .high, _ => fun (x, _) => 10 ≤ x

/-- Closedness by cases on the zone; coverage by hand. -/
def zoned : MultiEventModel cart Zone where
  regions := zones
  covers_whole _ := fun (x, _) _ => by
    by_cases h0 : x ≤ 0
    · exact ⟨.low, h0⟩
    by_cases h6 : x ≤ 6
    · exact ⟨.gate, by simp only [zones]; constructor <;> linarith⟩
    by_cases h10 : 10 ≤ x
    · exact ⟨.high, h10⟩
    · exact ⟨.free, by simp only [zones]; constructor <;> linarith⟩
  controller _ _ := fun (x, _) _ => pure (if x ≤ 6 then 1 else 0)

/--
info: fun (x : Config Unit ℝ (ℝ × ℝ)) => do
  let (model, plant) := (zoned, cart)
  let mut (k, c, s, t) := (x.mode, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s t
    let (s', d) ←
      do
        let i ← choose Zone
        evolve (ode := (plant.dynamics k c, timeODE)) (domain := fun (s, _) => model.regions i k s ∧ plant.domain k s)
            (s, 0)
    s := s'
    t := t + d
  return ⟨k, c, s, t⟩
-/
#guard_msgs in
#show_hp zoned

/-! ### Two regions -/

def wall : ℝ × ℝ → Prop := fun (x, _) => x ≤ 0

/-- All proofs by the defaults. -/
def walled : EventModel cart where
  event _ := wall
  controller _ _ _ _ := pure 0

/-- A custom region beyond the event boundary. -/
def walledCustom : EventModel cart where
  event _ := wall
  outside _ := fun (x, _) => 0 ≤ x
  controller _ _ _ _ := pure 0

/-- Closedness by hand, region by region. -/
def walledManual : EventModel cart where
  event _ := wall
  regions_closed
    | true => by regions_closed
    | false => by regions_closed
  controller _ _ _ _ := pure 0

example : walled.event () (0, 0) := by simp [walled, wall]
example : walled.regions true = walled.event := rfl
example (k : Unit) : IsClosed {s | walled.event k s ∧ cart.domain k s} := walled.event_closed k

/--
error: unsolved goals
case hQ
⊢ IsClosed {s | 0 < s.2}
---
error: (kernel) declaration has metavariables 'CPSLib.Tests.MultiEvent.walledOpen'
-/
#guard_msgs in
def walledOpen : EventModel openCart where
  event _ := wall
  controller _ _ _ _ := pure 0

-- Regions other than the event region and the region beyond it are rejected, even when they are
-- closed and cover the domain.
/--
error: could not synthesize default value for field 'regions_eq' of 'CPSLib.EventModel' using tactics
---
error: Tactic `rfl` failed: The left-hand side
  fun b ↦ if b = true then fun x ↦ wall else fun x x_1 ↦ True
is not definitionally equal to the right-hand side
  fun b ↦ if b = true then fun x ↦ wall else fun k s ↦ s ∈ closure {s' | ¬(fun x ↦ wall) k s'}

⊢ (fun b ↦ if b = true then fun x ↦ wall else fun x x_1 ↦ True) = fun b ↦
    if b = true then fun x ↦ wall else fun k s ↦ s ∈ closure {s' | ¬(fun x ↦ wall) k s'}
-/
#guard_msgs in
def walledOverride : EventModel cart where
  event _ := wall
  regions b := if b then fun _ => wall else fun _ _ => True
  controller _ _ _ _ := pure 0

/--
info: fun (x : Config Unit ℝ (ℝ × ℝ)) => do
  let (model, plant) := (walled, cart)
  let mut (k, c, s, t) := (x.mode, x.command, x.state, x.time)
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

end

end CPSLib.Tests.MultiEvent
