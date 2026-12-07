import CPSLib.Stdlib.ModelFacts
import CPSLib.Tactic.ShowHP

/-!
# Thermostat: three ways to trigger one controller

A room whose temperature `T`, in °C, rises by 1 per hour with the heater on and falls by 1 per
hour with it off. Time is in hours. The temperature should stay in the comfort band
`18 ≤ T ≤ 22`. There is no context, so `K` is `Unit`.

The three models differ in what ends a flow, and so in when the controller is asked again:

- `eventThermostat`, a `SimpleEventTriggeredModel` with two events: the temperature reaching 18
  and reaching 22. A flow ends at the latest at the first of them, so the controller is asked at
  18 and at 22.
- `sampledThermostat`, a `TimeTriggeredModel` whose flows last at most `ε`. The controller
  reads the temperature as before, but switches `ε` before the edge of the band, because the
  temperature moves by up to `ε` before it is asked again.
- `timerThermostat`, a `TimeTriggeredModel` whose controller reads only the time: the heater
  is on for exactly `ε`, then off for exactly `ε`. Its time constraint reads the command.

The first two share the plant `roomPlant`. The timer needs the plant `timedRoom`, whose command
also records when the current phase started and how long it has run.

`#show_hp` prints the hybrid program of each model.
-/

noncomputable section

open CPSLib

namespace CPSLib.Thermostat

/-! ### The room -/

/-- The heater setting, the controller's command. -/
inductive Heater | on | off

/-- The room: `T' = 1` with the heater on, `T' = -1` with it off, in °C per hour. No
temperature is below absolute zero. -/
def roomPlant : Plant (K := Unit) (S := ℝ) (C := Heater) (D := ℝ → ℝ) where
  dynamics _ h := match h with
    | .on => fun _T => 1
    | .off => fun _T => -1
  domain _ := fun T => -273 ≤ T

/-- The comfort band. -/
def Comfort (T : ℝ) : Prop := 18 ≤ T ∧ T ≤ 22

/-! ### Event-triggered: two events -/

/-- What the thermostat reacts to: the temperature falling to 18, and rising to 22. -/
inductive Threshold | tooCold | tooHot
  deriving Inhabited

/-- Heat when it is cold, stop when it is hot, and otherwise leave the heater as it is. -/
def eventController (h : Heater) (T : ℝ) : SetM Heater := do
  if T ≤ 18 then
    return .on
  else if 22 ≤ T then
    return .off
  else
    return h

/-- The thermostat that is asked whenever the temperature reaches 18 or 22. Each event has its
event region, where the flow runs until the event, and the region beyond it, by default the
closure of its complement, where the flow runs along and past the boundary. Closedness, coverage
and totality are proved by the defaults. -/
def eventThermostat : SimpleEventTriggeredModel roomPlant Threshold where
  events
    | .tooCold => fun _ T => 18 ≤ T
    | .tooHot => fun _ T => T ≤ 22
  controller _ h T _ := eventController h T

#show_hp eventThermostat

/-! ### Time-triggered: asked at least every `ε` -/

/-- The same decision with a margin of `ε`: the temperature moves by at most `ε` until the next
decision. -/
def sampledController (ε : PosReal) (h : Heater) (T : ℝ) : SetM Heater := do
  if T ≤ 18 + ε then
    return .on
  else if 22 - ε ≤ T then
    return .off
  else
    return h

/-- The thermostat that is asked at least every `ε`. The only constraint on a flow is the time
since the decision. -/
def sampledThermostat (ε : PosReal) : TimeTriggeredModel roomPlant where
  timeConstraint _ _ sinceDecision := sinceDecision ≤ ε
  controller _ h T _ := sampledController ε h T

#show_hp sampledThermostat

/-! ### Time-triggered: a timer -/

/-- The other setting. -/
def Heater.toggle : Heater → Heater
  | .on => .off
  | .off => .on

/-- What the timer commands: one phase of the heater. -/
structure Phase where
  heater : Heater
  /-- The time at which the phase started. -/
  startedAt : ℝ
  /-- How long the phase had run at the last decision. -/
  ranFor : ℝ := 0

/-- The room, commanded by a `Phase`, with the same rates in °C per hour. -/
def timedRoom : Plant (K := Unit) (S := ℝ) (C := Phase) (D := ℝ → ℝ) where
  dynamics _ phase := match phase.heater with
    | .on => fun _T => 1
    | .off => fun _T => -1

/-- Once the phase has run for `ε`, start the other phase now. Before that, keep the phase and
note how long it has run. The temperature is not read. -/
def timerController (ε : PosReal) (phase : Phase) (now : ℝ) : SetM Phase := do
  if now - phase.startedAt = ε then
    return { heater := phase.heater.toggle, startedAt := now }
  else
    return { phase with ranFor := now - phase.startedAt }

/-- The thermostat on a timer: on for exactly `ε`, off for exactly `ε`. A flow may run only for
the rest of its phase: what the phase had run at the decision and the time since the decision
together stay within `ε`. So the time constraint reads the command. -/
def timerThermostat (ε : PosReal) : TimeTriggeredModel timedRoom where
  timeConstraint _ phase sinceDecision := phase.ranFor + sinceDecision ≤ ε
  controller _ phase _ now := timerController ε phase now

#show_hp timerThermostat

end CPSLib.Thermostat
