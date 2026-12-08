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

noncomputable section

open CPSLib

open ACASX.Direct

namespace ACASX.Extra.Immediate.Simulation

/-- Exact executable counterpart of Model 1, with all nondeterminism supplied as choices. -/
def immediateResponseProgQ (rp hp rv alo : ℚ) (encounter : State) (advisory : AdvisoryQ)
    (choices : List Choice) : Option (List Entry) := do
  let mut (encounter, advisory) := (encounter, advisory)
  let mut trace : List Entry := []
  for choice in choices do
    advisory := choice.replacement.getD advisory
    if choice.replacement.isSome then
      unless LexplQ ⟨rp, hp, rv, alo⟩ encounter advisory do none
    let a := choice.acceleration
    let T := choice.duration
    unless 0 ≤ T ∧ Complies advisory alo encounter.v a ∧
        Complies advisory alo (encounter.v + a * T) a do none
    encounter := {
      r := encounter.r - rv * T
      h := encounter.h - encounter.v * T - a * T ^ 2 / 2
      v := encounter.v + a * T }
    trace := ⟨choice, encounter⟩ :: trace
  return trace.reverse


/-- Real counterpart consuming a list of real-valued supplied choices. -/
def immediateResponseProgR (rp hp rv alo : ℝ) (encounter : Encounter) (advisory : Advisory)
    (choices : List ChoiceR) : SetM Result := do
  let mut (encounter, advisory) := (encounter, advisory)
  for choice in choices do
    advisory := choice.replacement.getD advisory
    if choice.replacement.isSome then
      ensure (advisory.LoSafeFor encounter rp hp rv alo)
    let a := choice.acceleration
    let T := choice.duration
    ensure (0 ≤ T)
    ensure (∀ t ∈ Set.Icc 0 T, advisory.IsSatisfiedLo (encounter.v + a * t) a alo)
    encounter := {
      r := encounter.r - rv * T
      h := encounter.h - encounter.v * T - a * T ^ 2 / 2
      v := encounter.v + a * T }
  return { encounter, advisory }

/-- One real flight with the supplied advisory decision, acceleration, and duration. -/
def responseR (p : Parameters) (choice : ChoiceR)
    (initial : Encounter) (advisory : Advisory) : SetM (Encounter × Advisory) := do
  let next := choice.replacement.getD advisory
  if choice.replacement.isSome then
    ensure (next.LoSafeFor initial p.rp p.hp p.rv p.alo)
  let T : ℝ := choice.duration
  ensure (0 ≤ T)
  ensure (∀ t ∈ Set.Icc 0 T,
    next.IsSatisfiedLo (initial.v + choice.acceleration * t) choice.acceleration p.alo)
  return (arrival initial p.rv choice.acceleration T, next)

/-- Embed the successful Q program's final result into reals to compare outcome sets. -/
def rationalExecution (p : Parameters) (choices : List Choice)
    (initial : State) (advisory : AdvisoryQ) : SetM Result :=
  {result | ∃ trace, immediateResponseProgQ p.rp p.hp p.rv p.alo initial advisory choices =
      some trace ∧
    let (finalState, finalAdvisory) := finish initial advisory trace
    result = ⟨finalState.toReal, finalAdvisory.toReal⟩}

end ACASX.Extra.Immediate.Simulation
