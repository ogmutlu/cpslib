import CPSLib.Tactic.Triggered
import CPSLib.Stdlib.TriggeredLiveness

/-! Equivalence certificates, totality tactics, liveness, and shape checks for triggered
hybrid programs. -/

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

/-- 1-step deadlock freedom (`step_nonempty`) holds automatically from `total` + `PosReal`. -/
example (delay : PosReal) (st : ℝ) :
    (SetM.run ((timed.model delay).step st)).Nonempty :=
  (timed.model delay).step_nonempty trivial trivial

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

example (st : ℝ) : (SetM.run (event.model.step st)).Nonempty :=
  event.model.step_nonempty trivial trivial

@[time_triggered]
def timedWithUpdate (delay : PosReal) (mode : Bool) (st : ℝ) : SetM (Bool × ℝ × Unit × ℝ) := do
  let mut (mode, st, u, t) := (mode, st, (), (0 : ℝ))
  let n ← choose ℕ
  for _ in [:n] do
    mode ← pure (!mode)
    u ← choose Unit
    (st, t) ← evolve ((fun (_ : ℝ) => if mode then (1 : ℝ) else 0), timeODE)
      (fun ((_, t) : ℝ × ℝ) => t ≤ delay) (st, 0)
  return (mode, st, u, t)

example (delay : PosReal) (mode : Bool) (st : ℝ) :
    timedWithUpdate delay mode st = (timedWithUpdate.model delay).program mode st :=
  timedWithUpdate.eq_program delay mode st

example (delay : PosReal) (mode : Bool) (st : ℝ) :
    (SetM.run ((timedWithUpdate.model delay).step mode st)).Nonempty :=
  (timedWithUpdate.model delay).step_nonempty trivial trivial

#show_model timedWithUpdate

/-- `controller_total` handles `List` loops and `choose ℝ` + `ensure (lo ≤ x ∧ x ≤ hi)`. -/
def listLoopCtrl (b B : ℝ) (cars : List ℕ) (_st : ℝ) : SetM (ℕ → ℝ) := do
  let mut a : ℕ → ℝ := fun _ => 0
  for i in cars do
    let ai ← choose ℝ
    ensure (-B ≤ ai ∧ ai ≤ -b)
    a := Function.update a i ai
  return a

example (b B : ℝ) (cars : List ℕ) :
    (0 < b ∧ b ≤ B) → ∀ st : ℝ, True → (SetM.run (listLoopCtrl b B cars st)).Nonempty := by
  controller_total

/-- `certify_event` and `certify_timed` allow interactive `where` overrides for any obligation. -/
def customEventHP (st : ℝ) : SetM ℝ := do
  let mut st := st
  let n ← choose ℕ
  for _ in [:n] do
    let u ← choose Unit
    (st, _) ← evolve (plant.dynamics u, timeODE) (fun (st, _) => 0 ≤ st) (st, 0) <|>
      evolve (plant.dynamics u, timeODE) (fun (st, _) => st ≤ 0) (st, 0)
  return st

certify_event customEventHP where
  closed := by event_closed
  covers := by
    intro st hst
    exact closure_minimal (fun s hs => le_of_not_ge hs) (isClosed_le continuous_id continuous_const)
      hst
  total := by
    intro _ _ _
    exact ⟨(), trivial⟩
  eq_program := by
    have h := fst_map_inLoop (fun _ : ℝ => choose Unit)
      (eventFlow (fun (_ : Unit) (_ : ℝ) => (0 : ℝ)) (fun _ => True)
        (fun s => 0 ≤ s) (fun s => s ≤ 0)) st () 0
    simpa only [customEventHP, customEventHP.model, EventModel.program, inLoop, eventFlow, plant,
      Prod.mk.eta, bind_assoc, bind_pure, pure_bind, and_true] using h.symm

/-- Opt-in `HasProgress` produces a strictly positive step duration. -/
theorem timed_hasProgress (delay : PosReal) : (timed.model delay).HasProgress := by
  intro _ st _
  refine ⟨(), trivial, delay, delay.2, le_rfl, fun _ => st, rfl, fun _ _ => trivial, ?_⟩
  intro t _
  exact hasDerivWithinAt_const t (Set.Icc 0 delay) st

example (delay : PosReal) (st : ℝ) :
    ∃ res ∈ SetM.run ((timed.model delay).step st), 0 < res.2.2 :=
  (timed_hasProgress delay).step_positive_time trivial trivial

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
