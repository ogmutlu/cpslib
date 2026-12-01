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
also records the timing of the current phase.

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

/-- The thermostat that is asked at least every `ε`. The only constraint on a flow is its
duration. -/
def sampledThermostat (ε : PosReal) : TimeTriggeredModel roomPlant where
  timeConstraint _ _ d := d ≤ ε
  controller _ h T _ := sampledController ε h T

#show_hp sampledThermostat

/-! ### Time-triggered: a timer -/

/-- The other setting. -/
def Heater.toggle : Heater → Heater
  | .on => .off
  | .off => .on

/-- What the timer commands: the heater setting, the time at which it was set, and how long it
had been running at the last decision. -/
structure Phase where
  heater : Heater
  entered : ℝ
  elapsed : ℝ := 0

/-- The room, commanded by a `Phase`, with the same rates in °C per hour. -/
def timedRoom : Plant (K := Unit) (S := ℝ) (C := Phase) (D := ℝ → ℝ) where
  dynamics _ c := match c.heater with
    | .on => fun _T => 1
    | .off => fun _T => -1

/-- Once the phase has lasted `ε`, toggle the heater and note the time. Before that, keep the
heater and note how long the phase has lasted. The temperature is not read. -/
def timerController (ε : PosReal) (c : Phase) (t : ℝ) : SetM Phase := do
  if t - c.entered = ε then
    return { heater := c.heater.toggle, entered := t }
  else
    return { c with elapsed := t - c.entered }

/-- The thermostat on a timer: on for exactly `ε`, off for exactly `ε`. A flow may run only for
the rest of its phase, so the time constraint reads the command. -/
def timerThermostat (ε : PosReal) : TimeTriggeredModel timedRoom where
  timeConstraint _ c d := c.elapsed + d ≤ ε
  controller _ c _ t := timerController ε c t

#show_hp timerThermostat

end CPSLib.Thermostat
