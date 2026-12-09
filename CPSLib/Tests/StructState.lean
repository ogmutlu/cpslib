import CPSLib.Tactic.OdeDeriv
import CPSLib.Tactic.DeriveState
import CPSLib.Stdlib.Models

/-! States with named fields: the derived instances, `ode_deriv`, `event_closed` and
`controller_total` on a structure state. Run with `lake build CPSLib.Tests`. -/

namespace CPSLib.Tests.StructState

open CPSLib

abbrev Car := ℕ

/-- Positions and velocities of all cars. -/
structure LaneState where
  x : Car → ℝ
  v : Car → ℝ
  deriving ODEState

noncomputable example : IndexedDeriv Car LaneState := inferInstance
noncomputable example : TopologicalSpace LaneState := inferInstance
example : Continuous LaneState.x := LaneState.continuous_x

/-- Three fields, so that the middle one is reached by `snd` and then `fst`. -/
structure Point3 where
  x : ℝ
  y : ℝ
  z : ℝ
  deriving ODEState

example : Continuous Point3.y := Point3.continuous_y
example : Continuous Point3.z := Point3.continuous_z

/-! ### Ordinary ODEs on a structure state -/

/-- A falling ball. -/
structure Ball where
  x : ℝ
  v : ℝ
  deriving ODEState

def fall (g : ℝ) : Ball → Ball := fun ⟨_x, v⟩ => ⟨v, -g⟩

-- Energy is conserved.
example (g : ℝ) :
    HasPrime (Evolvable.denotation (fall g)) (fun _ => True)
      (fun s => s.v ^ 2 + 2 * g * s.x) (fun _ => 0) := by
  ode_deriv [fall]

-- Destructuring by field name, and a domain.
example (g : ℝ) :
    HasPrime (Evolvable.denotation (fall g)) (fun { x, .. } => 0 ≤ x)
      (fun { x, v } => x * v) (fun { x, v } => v ^ 2 - g * x) := by
  ode_deriv [fall]

-- With a clock.
example (g : ℝ) :
    HasPrime (Evolvable.denotation (fall g, timeODE)) (fun (_, t) => 0 ≤ t)
      (fun (s, t) => s.v + g * t) (fun _ => 0) := by
  ode_deriv [fall, timeODE]

-- Time-dependent.
def push : ℝ → Ball → Ball := fun t s => ⟨s.v, t⟩

example : HasPrime (Evolvable.denotation push) (fun _ => True)
    (fun s => s.x) (fun s => s.v) := by
  ode_deriv [push]

-- `v' = t` is not a function of the state, so `v' = 1` must be rejected.
example : True := by
  fail_if_success
    have : HasPrime (Evolvable.denotation push) (fun _ => True)
        (fun s => s.v) (fun _ => 1) := by
      ode_deriv [push]
  trivial

-- A wrong derivative must be rejected.
example : True := by
  fail_if_success
    have : ∀ g : ℝ, HasPrime (Evolvable.denotation (fall g)) (fun _ => True)
        (fun s => s.x) (fun s => -s.v) := by
      intro g
      ode_deriv [fall]
  trivial

def ballRegion (h : ℝ) : Ball → Prop := fun { x, v } => x ≤ h ∧ v ≤ 0

example (h : ℝ) : IsClosed {s | ballRegion h s} := by event_closed

/-- Cars `f` and `l` move with the accelerations `a`. -/
def lane (f l : Car) (a : Car → ℝ) : Set Car × (LaneState → LaneState) :=
  ({f, l}, fun s => ⟨s.v, a⟩)

/-! ### `ode_deriv` -/

example (f l : Car) (a : Car → ℝ) :
    HasPrime (Evolvable.denotation (lane f l a)) (fun _ => True)
      (fun s => s.x f - s.x l) (fun s => s.v f - s.v l) := by
  ode_deriv [lane]

/-- Destructuring by field name. -/
noncomputable def stopMargin (B : ℝ) (f l : Car) : LaneState → ℝ
  | { x, v } => (x l + v l ^ 2 / (2 * B)) - (x f + v f ^ 2 / (2 * B))

example (B : ℝ) (hB : 0 < B) (f l : Car) (a : Car → ℝ) :
    HasPrime (Evolvable.denotation (lane f l a)) (fun _ => True) (stopMargin B f l)
      (fun s => (s.v l * (B + a l) - s.v f * (B + a f)) / B) := by
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  ode_deriv [lane, stopMargin, divAsMul]
  field_simp [ne_of_gt hB]
  ring

/-- With a clock, as in the time-triggered flows. -/
example (B : ℝ) (hB : 0 < B) (f l : Car) (a : Car → ℝ) (ε : ℝ) :
    HasPrime (Evolvable.denotation (lane f l a, timeODE))
      (fun (s, t) => t ≤ ε ∧ 0 ≤ s.v f)
      (fun (s, t) => stopMargin B f l s - t)
      (fun (s, _) => (s.v l * (B + a l) - s.v f * (B + a f)) / B - 1) := by
  have divAsMul (p q : ℝ) : Div.div p q = p * q⁻¹ := div_eq_mul_inv p q
  ode_deriv [lane, stopMargin, timeODE, divAsMul]
  field_simp [ne_of_gt hB]
  ring

-- A wrong derivative must still be rejected.
example : True := by
  fail_if_success
    have : ∀ (f l : Car) (a : Car → ℝ), HasPrime (Evolvable.denotation (lane f l a))
        (fun _ => True) (fun s => s.x f) (fun s => s.v l) := by
      intro f l a
      ode_deriv [lane]
  trivial

/-! ### `event_closed` -/

def laneRegion (B : ℝ) (f l : Car) : LaneState → Prop :=
  fun { x, v } => x f ≤ x l ∧ x f + v f ^ 2 / (2 * B) ≤ x l + v l ^ 2 / (2 * B)

example (B : ℝ) (f l : Car) : IsClosed {s | laneRegion B f l s} := by event_closed
example (B : ℝ) (f l : Car) : IsClosed {s | s ∈ closure {s' | ¬ laneRegion B f l s'}} := by
  event_closed

/-! ### `controller_total` -/

/-- A controller that destructures the state by field name. -/
noncomputable def drive (A B : ℝ) (f l : Car) : LaneState → SetM ℝ
  | { x, v } => (do ensure (x f + v f ^ 2 / (2 * B) < x l); chooseFrom {a | -B ≤ a ∧ a ≤ A})
      <|> chooseFrom {a | -B ≤ a ∧ a ≤ -B}

example (A B : ℝ) (f l : Car) : ∀ s, (SetM.run (drive A B f l s)).Nonempty := by
  controller_total

/-! ### A state that extends another -/

/-- A falling ball with a clock of its own. -/
structure ClockedBall extends Ball where
  clock : ℝ
  deriving ODEState

example : ODEState ClockedBall (ℝ × ℝ × ℝ) := inferInstance
example (s : ClockedBall) : ODEState.toFields s = (s.x, s.v, s.clock) := rfl
example : Continuous ClockedBall.toBall := ClockedBall.continuous_toBall
example : Continuous ClockedBall.clock := ClockedBall.continuous_clock

-- The fields of the parent are continuous through it.
example : IsClosed {s : ClockedBall | 0 ≤ s.x ∧ s.clock ≤ 1} := by event_closed

/-- The ball falls, and its clock runs. -/
def clockedFall (g : ℝ) : ClockedBall → ClockedBall
  | { v, .. } =>
    { x := v
      v := -g
      clock := 1 }

example (g : ℝ) :
    HasPrime (Evolvable.denotation (clockedFall g)) (fun _ => True)
      (fun s => s.v + g * s.clock) (fun _ => 0) := by
  ode_deriv [clockedFall]

end CPSLib.Tests.StructState
