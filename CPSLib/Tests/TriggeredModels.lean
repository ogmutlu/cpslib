import CPSLib.Tactic.Triggered

/-! Equivalence certificates and shape checks for triggered hybrid programs. -/

namespace CPSLib.Tests.TriggeredModels

open CPSLib.Refinement

def plant : Plant ℝ Unit (ℝ → ℝ) where
  dynamics := fun _ _ => 0
  domain := fun _ => True

@[time_triggered (plant := plant)]
def timed (delay : PosReal) (st : ℝ) (u : Unit) (t : ℝ) : SetM (ℝ × Unit × ℝ) := do
  let mut (st, u, t) := (st, u, t)
  let n ← choose ℕ
  for _ in [:n] do
    u ← choose Unit
    (st, t) ← evolve (plant.dynamics u, timeODE)
      (fun (st, t) => t ≤ delay ∧ plant.domain st) (st, 0)
  return (st, u, t)

example (delay : PosReal) (st : ℝ) (u : Unit) (t : ℝ) :
    timed delay st u t = (timed.model delay).program st u t :=
  timed.eq_program delay st u t

structure Result where
  state : ℝ

@[event_triggered]
def event (st : ℝ) : SetM Result := do
  let mut st := st + 1
  let n ← choose ℕ
  for _ in [:n] do
    let u ← choose Unit
    (st, _) ← evolve (plant.dynamics u, timeODE)
      (fun (st, _) => 0 ≤ st ∧ plant.domain st) (st, 0) <|>
      evolve (plant.dynamics u, timeODE)
        (fun (st, _) => closedComplement (fun x : ℝ => 0 ≤ x) st ∧ plant.domain st) (st, 0)
  return { state := st }

example (st : ℝ) :
    event st = Result.mk <$> (Prod.fst <$> event.model.program (st + 1)) :=
  event.eq_program st

/-- error: expected loop range `[:n]` for the chosen iteration count -/
#guard_msgs (substring := true) in
@[time_triggered]
def fixedRange (delay : PosReal) (st : ℝ) : SetM ℝ := do
  let mut st := st
  let _n ← choose ℕ
  for _ in [:5] do
    let u ← choose Unit
    (st, _) ← evolve (plant.dynamics u, timeODE)
      (fun ((_, t) : ℝ × ℝ) => t ≤ delay) (st, 0)
  return st

/-- error: expected evolution to start at `(st, 0)` with the current state -/
#guard_msgs (substring := true) in
@[event_triggered]
def nonzeroClock (st : ℝ) : SetM ℝ := do
  let mut st := st
  let n ← choose ℕ
  for _ in [:n] do
    let u ← choose Unit
    (st, _) ← evolve (plant.dynamics u, timeODE)
      (fun ((st, _) : ℝ × ℝ) => 0 ≤ st) (st, 0) <|>
      evolve (plant.dynamics u, timeODE) (fun ((st, _) : ℝ × ℝ) => st ≤ 0) (st, 1)
  return st

end CPSLib.Tests.TriggeredModels
