import CPSLib.Stdlib.ModelFacts
import CPSLib.Tactic.ShowHP

/-!
# Thermostat: three ways to trigger one controller

A room whose temperature `T`, in °C, rises by 1 per hour with the heater on and falls by 1 per
hour with it off. Time is in hours. The temperature should stay in the comfort band
`18 ≤ T ≤ 22`. There is no context, so `K` is `Unit`.

The three models differ in what ends a flow, and so in when the controller is asked again:

- `eventThermostat`, an `EventTriggeredModel` with three zones. A flow ends at the latest when
  the temperature leaves its zone, so the controller is asked at 18 and at 22.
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

/-! ### Event-triggered: three zones, two events -/

/-- The zones of the temperature. Neighbouring zones share their boundary. -/
inductive Zone | cold | comfort | hot

/-- The region of each zone. The middle one is the comfort band. -/
def zone : Zone → ℝ → Prop
  | .cold => fun T => -273 ≤ T ∧ T ≤ 18
  | .comfort => fun T => 18 ≤ T ∧ T ≤ 22
  | .hot => fun T => 22 ≤ T

/-- Heat when it is cold, stop when it is hot, and otherwise leave the heater as it is. -/
def eventController (h : Heater) (T : ℝ) : SetM Heater := do
  if T ≤ 18 then
    return .on
  else if 22 ≤ T then
    return .off
  else
    return h

/-- The thermostat that is asked whenever the temperature leaves its zone. Closedness of the
zones and totality of the controller are proved by the defaults. -/
def eventThermostat : EventTriggeredModel roomPlant Zone where
  regions i _ _ := zone i
  controller _ h T _ := eventController h T
  covers_whole _ h T hT := by
    by_cases hCold : T ≤ 18
    · exact ⟨.cold, h, hT, hCold⟩
    by_cases hHot : 22 ≤ T
    · exact ⟨.hot, h, hHot⟩
    · exact ⟨.comfort, h, by simp only [zone]; constructor <;> linarith⟩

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
