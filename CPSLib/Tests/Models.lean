import CPSLib.Tactic.ShowHP

/-! One model of every kind, with the closedness and coverage proofs left to the defaults where
they are automatic, and `#show_hp` for each. Last, a model with interrupts. -/

namespace CPSLib.Tests.Models

open CPSLib

-- As in the lakefile, so that the expected messages match under `lake env lean` too.
set_option linter.style.setOption false
set_option pp.unicode.fun true

-- Flows, and so models, are noncomputable, as in the examples.
noncomputable section

/-- A cart on a line: position and velocity, driven by an acceleration. -/
def cart : Plant (ℝ × ℝ) ℝ where
  dynamics _ a := fun (_, v) => (v, a)
  domain _ := fun (_, v) => 0 ≤ v

/-- The same cart with an open domain. -/
def openCart : Plant (ℝ × ℝ) ℝ where
  dynamics _ a := fun (_, v) => (v, a)
  domain _ := fun (_, v) => 0 < v

/-! ### Simple time-triggered -/

/-- A decision at least every second. -/
def everySecond : SimpleTimeTriggeredModel cart where
  period := ⟨1, one_pos⟩
  controller _ _ _ _ := pure 0

/--
info: fun (x : Config Unit ℝ (ℝ × ℝ)) => do
  let model := everySecond
  let plant := cart
  let mut (k, c, s, time) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s time
    let mut τ : ℝ := 0
    (s, τ) ←
      evolve (ode := (plant.dynamics k c, timeODE))
          (domain := fun (s, τ) => τ ≤ (model.period : ℝ) ∧ plant.domain k s)
          (s, τ)
    time := time + τ
  return ⟨k, c, s, time⟩
-/
#guard_msgs in
#show_hp (detail := .fields) (check := true) everySecond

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

/-- One event; all proofs by the defaults. -/
def walled : SimpleEventTriggeredModel cart Unit where
  events _ _ := wall
  controller _ _ _ _ := pure 0

/--
info: fun (x : Config Unit ℝ (ℝ × ℝ)) => do
  let model := walled
  let plant := cart
  let mut (k, c, s, time) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s time
    let mut τ : ℝ := 0
    (s, τ) ←
      evolve (ode := (plant.dynamics k c, timeODE))
            (domain := fun (s, _) => model.events () k s ∧ plant.domain k s)
            (s, τ) <|>
          evolve (ode := (plant.dynamics k c, timeODE))
            (domain := fun (s, _) => model.beyond () k s ∧ plant.domain k s)
            (s, τ)
    time := time + τ
  return ⟨k, c, s, time⟩
-/
#guard_msgs in
#show_hp (detail := .fields) (check := true) walled

/-- One event with three zones of the line: closed by cases on the zone, and covered because one
of the three zones always holds. Both by the defaults. -/
inductive Zone | low | gate | high

def zones : Zone → ℝ × ℝ → Prop
  | .low => fun (x, _) => x ≤ 0
  | .gate => fun (x, _) => 0 ≤ x ∧ x ≤ 6
  | .high => fun (x, _) => 6 ≤ x

def zoned : EventTriggeredModel cart (fun _ : Unit => Zone) where
  regions _ i _ := zones i
  controller _ _ _ _ := pure 0

/--
info: fun (x : Config Unit ℝ (ℝ × ℝ)) => do
  let model := zoned
  let plant := cart
  let mut (k, c, s, time) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s time
    let mut τ : ℝ := 0
    (s, τ) ←
      do
        let regionOf ← choose (Unit → Zone)
        evolve (ode := (plant.dynamics k c, timeODE))
            (domain := fun (s, _) => (∀ e, model.regions e (regionOf e) k s) ∧ plant.domain k s)
            (s, τ)
    time := time + τ
  return ⟨k, c, s, time⟩
-/
#guard_msgs in
#show_hp (detail := .fields) (check := true) zoned

/-! ### State-dependent switching -/

inductive Side | left | right

def sides : Side → ℝ × ℝ → Prop
  | .left => fun (x, _) => x ≤ 0
  | .right => fun (x, _) => 0 ≤ x

/-- A cart pushed towards the origin from either side; the command picks the side. -/
def towardsOrigin : Plant (ℝ × ℝ) Side where
  dynamics _ p := match p with
    | .left => fun (_, v) => (v, 1)
    | .right => fun (_, v) => (v, -1)

/-- One constraint, read from the command, so a triggered model and not an event-triggered one;
closedness by the default, side by side; the controller keeps the side or switches to one whose
region holds. -/
def bySide : TriggeredModel towardsOrigin where
  constraints _ _ p s _ := sides p s
  controller _ p s _ := chooseFrom {p' | p' = p ∨ sides p' s}
  controller_total _ p _ _ := ⟨p, Or.inl rfl⟩

/--
info: fun (x : Config Unit Side (ℝ × ℝ)) => do
  let model := bySide
  let plant := towardsOrigin
  let mut (k, c, s, time) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s time
    let mut τ : ℝ := 0
    (s, τ) ←
      evolve (ode := (plant.dynamics k c, timeODE))
          (domain := fun (s, τ) => model.constraints () k c s τ)
          (s, τ)
    time := time + τ
  return ⟨k, c, s, time⟩
-/
#guard_msgs in
#show_hp (detail := .fields) (check := true) bySide

/-! ### Time-dependent switching -/

/--
info: fun (f : ℕ → ℝ → ℝ) (next : ℕ → ℕ) (ζ : ℕ → PosReal) (x : Config Unit (Switched.Switch ℕ) ℝ) => do
  let model := Switched.periodic f next ζ
  let plant : Plant ℝ (Switched.Switch ℕ) := Switched.commanded f
  let mut (k, c, s, time) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s time
    let mut τ : ℝ := 0
    (s, τ) ←
      evolve (ode := (plant.dynamics k c, timeODE))
          (domain := fun (s, τ) => model.timeConstraint k c τ)
          (s, τ)
    time := time + τ
  return ⟨k, c, s, time⟩
-/
#guard_msgs in
#show_hp (detail := .fields) (check := true) fun (f : ℕ → ℝ → ℝ) (next : ℕ → ℕ) (ζ : ℕ → PosReal) =>
  Switched.periodic (S := ℝ) f next ζ

/-! ### A jump the controller chooses -/

/-- A cart whose command is an acceleration and, optionally, a new position. -/
def jumpCart : Plant (ℝ × ℝ) (ℝ × Option ℝ) where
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
  let model := relocating
  let plant := jumpCart
  let mut (k, c, s, time) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s time
    s := model.reset k c s
    let mut τ : ℝ := 0
    (s, τ) ←
      evolve (ode := (plant.dynamics k c, timeODE))
          (domain := fun (s, τ) => τ ≤ (model.period : ℝ) ∧ plant.domain k s)
          (s, τ)
    time := time + τ
  return ⟨k, c, s, time⟩
-/
#guard_msgs in
#show_hp (detail := .fields) (check := true) relocating

/-! ### Several events -/

/-- What the cart reacts to. -/
inductive Mark | wall | fast
  deriving Inhabited

/-- Two events, each with its event region and the region beyond it. All proofs by the defaults. -/
def marked : SimpleEventTriggeredModel cart Mark where
  events
    | .wall => fun _ (x, _) => x ≤ 0
    | .fast => fun _ (_, v) => v ≤ 5
  controller _ _ _ _ := pure 0

/--
info: fun (x : Config Unit ℝ (ℝ × ℝ)) => do
  let model := marked
  let plant := cart
  let mut (k, c, s, time) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s time
    let mut τ : ℝ := 0
    (s, τ) ←
      do
        let inside ← choose (Mark → Bool)
        evolve (ode := (plant.dynamics k c, timeODE))
            (domain := fun (s, _) =>
            (∀ e, if inside e then model.events e k s else model.beyond e k s) ∧ plant.domain k s)
            (s, τ)
    time := time + τ
  return ⟨k, c, s, time⟩
-/
#guard_msgs in
#show_hp (detail := .fields) (check := true) marked

/-- The regions of each event: three zones of the position, two of the speed. -/
abbrev MarkRegion : Mark → Type
  | .wall => Zone
  | .fast => Bool

/-- Events with different regions; closedness and coverage by the defaults, one event at a
time. -/
def zonedAndFast : EventTriggeredModel cart MarkRegion where
  regions
    | .wall, .low => fun _ (x, _) => x ≤ 0
    | .wall, .gate => fun _ (x, _) => 0 ≤ x ∧ x ≤ 6
    | .wall, .high => fun _ (x, _) => 6 ≤ x
    | .fast, true => fun _ (_, v) => v ≤ 5
    | .fast, false => fun _ (_, v) => 5 ≤ v
  controller _ _ _ _ := pure 0

/--
info: fun (x : Config Unit ℝ (ℝ × ℝ)) => do
  let model := zonedAndFast
  let plant := cart
  let mut (k, c, s, time) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s time
    let mut τ : ℝ := 0
    (s, τ) ←
      do
        let regionOf ← choose ((e : Mark) → MarkRegion e)
        evolve (ode := (plant.dynamics k c, timeODE))
            (domain := fun (s, _) => (∀ e, model.regions e (regionOf e) k s) ∧ plant.domain k s)
            (s, τ)
    time := time + τ
  return ⟨k, c, s, time⟩
-/
#guard_msgs in
#show_hp (detail := .fields) (check := true) zonedAndFast

/-! ### Interrupts -/

/-- A cart pushed by a wind, the context, which the environment owns. -/
def windyCart : Plant (ℝ × ℝ) ℝ ℝ where
  dynamics wind a := fun (_, v) => (v, a + wind)
  domain _ := fun (_, v) => 0 ≤ v

/-- The wind may change at any time during a flow, without a new decision. -/
def gusty : SimpleTimeTriggeredModel windyCart where
  period := ⟨1, one_pos⟩
  interrupt _ _ _ := chooseFrom {wind | |wind| ≤ 1}
  controller _ _ _ _ := pure 0

/--
info: fun (x : Config ℝ ℝ (ℝ × ℝ)) => do
  let model := gusty
  let plant := windyCart
  let mut (k, c, s, time) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← model.controller k c s time
    let mut τ : ℝ := 0
    (s, τ) ←
      evolve (ode := (plant.dynamics k c, timeODE))
          (domain := fun (s, τ) => τ ≤ (model.period : ℝ) ∧ plant.domain k s)
          (s, τ)
    let m ← choose ℕ
    for _ in [:m] do
      k ← model.interrupt k c s
      (s, τ) ←
        evolve (ode := (plant.dynamics k c, timeODE))
            (domain := fun (s, τ) => τ ≤ (model.period : ℝ) ∧ plant.domain k s)
            (s, τ)
    time := time + τ
  return ⟨k, c, s, time⟩
-/
#guard_msgs in
#show_hp (detail := .fields) (check := true) gusty

/-- With interrupts the safety argument has a third obligation: the flow that goes on after an
interrupt stays in the invariant. Without interrupts it is proved by default. -/
example : gusty.Safety (fun _ _ _ => True) where
  controller _ _ _ _ _ _ _ := fun _ _ _ _ => trivial
  interrupt _ _ _ _ _ _ := fun _ _ _ _ => trivial

-- The default proof of that obligation fails for a model with interrupts.
/--
error: could not synthesize default value for field 'interrupt' of 'CPSLib.SimpleTimeTriggeredModel.Safety' using tactics
---
error: the model has interrupts: show that the flow after an interrupt stays in the invariant
k✝ c✝ : ℝ
s✝ : ℝ × ℝ
a✝ : True
k'✝ : ℝ
h : k'✝ ∈ (gusty.interrupt k✝ c✝ s✝).run
⊢ windyCart.StaysIn (fun x ↦ True) gusty.period k'✝ c✝ s✝
-/
#guard_msgs in
example : gusty.Safety (fun _ _ _ => True) where
  controller _ _ _ _ _ _ _ := fun _ _ _ _ => trivial

-- An event-triggered model cannot have interrupts.
/--
error: could not synthesize default value for field 'interrupt_eq' of 'CPSLib.SimpleEventTriggeredModel' using tactics
---
error: Tactic `rfl` failed: The left-hand side
  fun x x_1 x_2 ↦ chooseFrom {wind | |wind| ≤ 1}
is not definitionally equal to the right-hand side
  fun x x_1 x_2 ↦ abort

⊢ (fun x x_1 x_2 ↦ chooseFrom {wind | |wind| ≤ 1}) = fun x x_1 x_2 ↦ abort
-/
#guard_msgs in
example : SimpleEventTriggeredModel windyCart Unit where
  events _ _ _ := True
  interrupt _ _ _ := chooseFrom {wind | |wind| ≤ 1}
  controller _ _ _ _ := pure 0

/-! ### Writing out the fields

By default the fields of the model and its plant are written out, defaults such as `beyond`
included. The tests above keep them by name with `(detail := .fields)`. The definitions they call, such as `wall`, are not unfolded. -/

/--
info: fun (x : Config Unit ℝ (ℝ × ℝ)) => do
  let mut (k, c, s, time) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← pure 0
    let mut τ : ℝ := 0
    (s, τ) ←
      evolve (ode :=
            (fun (x : ℝ × ℝ) ↦
              match x with
              | (fst, v) => (v, c),
              timeODE))
            (domain := fun (s, _) =>
            wall s ∧
              match s with
              | (fst, v) => 0 ≤ v)
            (s, τ) <|>
          evolve (ode :=
            (fun (x : ℝ × ℝ) ↦
              match x with
              | (fst, v) => (v, c),
              timeODE))
            (domain := fun (s, _) =>
            s ∈ closure {s' : ℝ × ℝ | ¬wall s'} ∧
              match s with
              | (fst, v) => 0 ≤ v)
            (s, τ)
    time := time + τ
  return ⟨k, c, s, time⟩
-/
#guard_msgs in
#show_hp (check := true) walled

/--
info: fun (x : Config ℝ ℝ (ℝ × ℝ)) => do
  let mut (k, c, s, time) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    c ← pure 0
    let mut τ : ℝ := 0
    (s, τ) ←
      evolve (ode :=
          (fun (x : ℝ × ℝ) ↦
            match x with
            | (fst, v) => (v, c + k),
            timeODE))
          (domain := fun (s, τ) =>
          τ ≤ 1 ∧
            match s with
            | (fst, v) => 0 ≤ v)
          (s, τ)
    let m ← choose ℕ
    for _ in [:m] do
      k ← chooseFrom {wind : ℝ | |wind| ≤ 1}
      (s, τ) ←
        evolve (ode :=
            (fun (x : ℝ × ℝ) ↦
              match x with
              | (fst, v) => (v, c + k),
              timeODE))
            (domain := fun (s, τ) =>
            τ ≤ 1 ∧
              match s with
              | (fst, v) => 0 ≤ v)
            (s, τ)
    time := time + τ
  return ⟨k, c, s, time⟩
-/
#guard_msgs in
#show_hp (check := true) gusty

-- A model that is a variable has no values to write out: its fields stay, the plant's are written
-- out.
/--
info: fun (m : SimpleTimeTriggeredModel cart) (x : Config Unit ℝ (ℝ × ℝ)) => do
  let model := m
  let plant := cart
  let mut (k, c, s, time) := (x.context, x.command, x.state, x.time)
  let n ← choose ℕ
  for _ in [:n] do
    k ← model.environment k s
    c ← model.controller k c s time
    s := model.reset k c s
    let mut τ : ℝ := 0
    (s, τ) ←
      evolve (ode :=
          (fun (x : ℝ × ℝ) ↦
            match x with
            | (fst, v) => (v, c),
            timeODE))
          (domain := fun (s, τ) =>
          τ ≤ (model.period : ℝ) ∧
            match s with
            | (fst, v) => 0 ≤ v)
          (s, τ)
    let m' ← choose ℕ
    for _ in [:m'] do
      k ← model.interrupt k c s
      (s, τ) ←
        evolve (ode :=
            (fun (x : ℝ × ℝ) ↦
              match x with
              | (fst, v) => (v, c),
              timeODE))
            (domain := fun (s, τ) =>
            τ ≤ (model.period : ℝ) ∧
              match s with
              | (fst, v) => 0 ≤ v)
            (s, τ)
    time := time + τ
  return ⟨k, c, s, time⟩
-/
#guard_msgs in
#show_hp (check := true) fun (m : SimpleTimeTriggeredModel cart) => m

end

end CPSLib.Tests.Models
