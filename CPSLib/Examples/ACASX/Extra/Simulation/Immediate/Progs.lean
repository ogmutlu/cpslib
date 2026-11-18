import CPSLib.Examples.ACASX.Extra.Simulation.Immediate.Definitions
import CPSLib.Examples.ACASX.Extra.Liveness

/-!
# Supplied-choice Model 1 programs

`immediateResponseProgQ` consumes the supplied keep/replace, acceleration, and
flight-duration choices in order. Every guard and exact state update appears in
its body. It returns `none` on rejection, or every completed segment on success.
The choice-list length supplies the HP's iteration count.

Parameter bounds are assumptions of the refinement theorems, not runtime checks
in Q. Retaining the advisory does not add an initial safe-region test. Endpoint
compliance suffices for these constant-acceleration segments, as proved separately.
There is no numerical integration or sampling in this program. The matching real
program and rational execution embedding follow below. Shorter executions are
represented by shorter choice lists or a shorter final duration.
-/

open CPSLib

namespace ACASX.Extra.Immediate.Simulation

/-- Exact executable counterpart of Model 1, with all nondeterminism supplied as choices. -/
def immediateResponseProgQ (p : Parameters) (initial : State) (advisory : AdvisoryQ)
    (choices : List Choice) : Option (List Entry) := do
  let mut state := initial
  let mut active := advisory
  let mut trace : List Entry := []
  for choice in choices do
    let next := choice.replacement.getD active
    if choice.replacement.isSome then
      unless LexplQ p state next do none
    let a := choice.acceleration
    let T := choice.duration
    unless 0 ≤ T ∧ Complies next p.alo state.v a ∧
        Complies next p.alo (state.v + a * T) a do none
    state := {
      r := state.r - p.rv * T
      h := state.h - state.v * T - a * T ^ 2 / 2
      v := state.v + a * T }
    active := next
    trace := ⟨choice, state⟩ :: trace
  return trace.reverse


/-- Real counterpart consuming a list of real-valued supplied choices. -/
noncomputable def immediateResponseProgR (p : Parameters) (choices : List ChoiceR)
    (initial : Encounter) (advisory : Advisory) : SetM Result := do
  let mut state := initial
  let mut active := advisory
  for choice in choices do
    let next := choice.replacement.getD active
    if choice.replacement.isSome then
      ensure (next.LoSafeFor state p.rp p.hp p.rv p.alo)
    let a := choice.acceleration
    let T := choice.duration
    ensure (0 ≤ T)
    ensure (∀ t ∈ Set.Icc 0 T, next.IsSatisfiedLo (state.v + a * t) a p.alo)
    state := {
      r := state.r - p.rv * T
      h := state.h - state.v * T - a * T ^ 2 / 2
      v := state.v + a * T }
    active := next
  return ⟨state, active⟩

/-- One real flight with the supplied advisory decision, acceleration, and duration. -/
noncomputable def responseR (p : Parameters) (choice : ChoiceR)
    (initial : Encounter) (advisory : Advisory) : SetM (Encounter × Advisory) := do
  let next := choice.replacement.getD advisory
  if choice.replacement.isSome then
    ensure (next.LoSafeFor initial p.rp p.hp p.rv p.alo)
  let T : ℝ := choice.duration
  ensure (0 ≤ T)
  ensure (∀ t ∈ Set.Icc 0 T,
    next.IsSatisfiedLo (initial.v + choice.acceleration * t) choice.acceleration p.alo)
  return (arrival initial p.rv choice.acceleration T, next)

/-- Embed the successful Q program's final result into reals for `CPSLib.Refines`. -/
def rationalExecution (p : Parameters) (choices : List Choice)
    (initial : State) (advisory : AdvisoryQ) : SetM Result :=
  {result | ∃ trace, immediateResponseProgQ p initial advisory choices = some trace ∧
    result = ⟨(finish initial advisory trace).1.toReal,
      (finish initial advisory trace).2.toReal⟩}

end ACASX.Extra.Immediate.Simulation
