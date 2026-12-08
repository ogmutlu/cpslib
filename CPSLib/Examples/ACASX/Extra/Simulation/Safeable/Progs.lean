import CPSLib.Examples.ACASX.Extra.Simulation.Safeable.Definitions
import CPSLib.Examples.ACASX.Extra.Liveness

/-!
# Supplied-round Model 5 programs

Each round selects an advisory, checks safeability at clock zero, resets the
clock, and executes its supplied flights. Q uses rational arithmetic and
endpoint checks. R uses the implicit real safeability guard and checks the
continuous flight domain. Parameter bounds are hypotheses of the equivalence proof.
-/

open CPSLib

open ACASX.Direct

namespace ACASX.Extra.Safeable.Simulation

/-- Exact rational Model 5 candidate with both nondeterministic loop counts supplied as lists. -/
def safeableResponseProgQ (p : Parameters) (initial : TimedState)
    (_advisory : AdvisoryQ) (rounds : List Round) : Option (List Entry) := do
  let mut state := initial
  let mut trace : List Entry := []
  for round in rounds do
    let active := round.advisory
    unless SafeableQ p { state with clock := 0 } active do none
    let before := state
    state := { state with clock := 0 }
    let mut flights : List FlightEntry := []
    for command in round.flights do
      let a := command.acceleration
      let T := command.duration
      unless 0 ≤ T ∧ state.clock ≤ p.horizon ∧ state.clock + T ≤ p.horizon ∧
          Complies p active state.encounter.v a ∧
          Complies p active (state.encounter.v + a*T) a do none
      let encounter := state.encounter
      state := {
        encounter := {
          r := encounter.r - p.rv*T
          h := encounter.h - encounter.v*T - a*T^2/2
          v := encounter.v + a*T }
        clock := state.clock + T }
      flights := ⟨command, state⟩ :: flights
    trace := ⟨active, before, state, flights.reverse⟩ :: trace
  return trace.reverse

def AdvisoryQ.toReal (advisory : AdvisoryQ) : TwoSidedAdvisory :=
  ⟨advisory.direction, advisory.lower, advisory.upper⟩

def TimedState.toReal (state : TimedState) : Encounter × ℝ :=
  (state.encounter.toReal, state.clock)

structure CommandR where
  acceleration : ℝ
  duration : ℝ

structure RoundR where
  advisory : TwoSidedAdvisory
  flights : List CommandR

def commandToReal (command : Command) : CommandR :=
  ⟨command.acceleration, command.duration⟩

def Round.toReal (round : Round) : RoundR :=
  ⟨round.advisory.toReal, round.flights.map commandToReal⟩

def Parameters.duration (p : Parameters) (horizon : 0 ≤ p.horizon) : Duration :=
  ⟨p.horizon, by exact_mod_cast horizon⟩

/-- Real Model 5 program with the supplied advisory choices, accelerations, and durations. -/
noncomputable def safeableResponseProgR (p : Parameters) (horizon : 0 ≤ p.horizon)
    (rounds : List RoundR) (initial : Encounter × ℝ) (advisory : TwoSidedAdvisory) :
    SetM TimedResult := do
  let mut (currentEncounter, active, currentClock) := (initial.1, advisory, initial.2)
  for round in rounds do
    active := round.advisory
    ensure (active.SafeableFor currentEncounter p.rp p.hp p.rv p.alo p.aup
      (p.duration horizon) 0 p.vloEx p.vupEx)
    let mut state := (currentEncounter, (0 : ℝ))
    for command in round.flights do
      let a := command.acceleration
      let T := command.duration
      let (encounter, clock) := state
      ensure (0 ≤ T)
      ensure (∀ t ∈ Set.Icc 0 T,
        domainClocked p.alo p.aup (.bounded (p.duration horizon)) a active
          (Safeable.flight encounter p.rv a clock t))
      state := ({
        r := encounter.r - p.rv * T
        h := encounter.h - encounter.v * T - a * T ^ 2 / 2
        v := encounter.v + a * T }, clock + T)
    (currentEncounter, currentClock) := state
  return { encounter := currentEncounter, advisory := active, t := currentClock }

/-- The last rational state and advisory, with the initial values for an empty run. -/
def finishQ (initial : TimedState) (advisory : AdvisoryQ) (trace : List Entry) :
    TimedState × AdvisoryQ :=
  match trace.getLast? with
  | none => (initial, advisory)
  | some entry => (entry.after, entry.advisory)

/-- The final timed result represented by a successful rational trace. -/
def finish (initial : TimedState) (advisory : AdvisoryQ) (trace : List Entry) : TimedResult :=
  let (state, active) := finishQ initial advisory trace
  { encounter := state.encounter.toReal, advisory := active.toReal, t := state.clock }

/-- Embed successful rational final results into reals. -/
def rationalExecution (p : Parameters) (rounds : List Round)
    (initial : TimedState) (advisory : AdvisoryQ) : SetM TimedResult :=
  {result | ∃ trace, safeableResponseProgQ p initial advisory rounds = some trace ∧
    result = finish initial advisory trace}

end ACASX.Extra.Safeable.Simulation
