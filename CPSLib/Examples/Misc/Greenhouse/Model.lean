import CPSLib.Stdlib.ModelFacts
import CPSLib.Tactic.ShowHP
import CPSLib.Tactic.DeriveState

/-!
# Greenhouse: one controller that reacts to several events

The air of a greenhouse has a temperature, in °C, and a humidity, in %. A heater raises the
temperature by 1 per hour and without it the temperature falls by 1 per hour; a mister raises the
humidity by 5 per hour and without it the humidity falls by 5 per hour. The air should stay in
the comfort band of both: `18 ≤ temp ≤ 22` and `40 ≤ humidity ≤ 60`.

The controller reacts to two events: the temperature leaves its band, and the humidity leaves its
band. Each event splits the state space into three bands (`low`, `comfort`, `high`), so the two
together split it into nine cells. The model states the six bands and never the nine cells:
`climateControl` is an `EventTriggeredModel` whose flow stays in one band of every quantity. With
`n` quantities the model states `3 * n` bands for `3 ^ n` cells, and the controller has one test
per quantity.

`#show_hp` prints the hybrid program: one `evolve`, whose evolution domain is the conjunction of
the chosen band of every quantity.
-/

noncomputable section

open CPSLib

namespace CPSLib.Greenhouse

/-! ### The air -/

/-- The air of the greenhouse: temperature in °C and humidity in %. -/
structure Air where
  temp : ℝ
  humidity : ℝ
  deriving ODEState

/-- A device is on or off. -/
inductive Switch | on | off

/-- What the controller sets. -/
structure Devices where
  heater : Switch
  mister : Switch

/-- The rates of change: `temp' = 1` with the heater on and `-1` with it off, in °C per hour;
`humidity' = 5` with the mister on and `-5` with it off, in % per hour. -/
def airODE (devices : Devices) : Air → Air := fun _ =>
  { temp := match devices.heater with
      | .on => 1
      | .off => -1
    humidity := match devices.mister with
      | .on => 5
      | .off => -5 }

/-- The greenhouse: its air changes as the devices are set. -/
def greenhouse : Plant Air Devices where
  dynamics _ := airODE

/-! ### The events -/

/-- What the controller reacts to: a quantity leaves its band. -/
inductive Quantity | temperature | humidity
  deriving Inhabited

/-- The regions of each event. -/
inductive Band | low | comfort | high

/-- The table of regions: where band `band` of `quantity` holds. Six bands, for nine cells. -/
def inBand : Quantity → Band → Air → Prop
  | .temperature, .low => fun air => air.temp ≤ 18
  | .temperature, .comfort => fun air => 18 ≤ air.temp ∧ air.temp ≤ 22
  | .temperature, .high => fun air => 22 ≤ air.temp
  | .humidity, .low => fun air => air.humidity ≤ 40
  | .humidity, .comfort => fun air => 40 ≤ air.humidity ∧ air.humidity ≤ 60
  | .humidity, .high => fun air => 60 ≤ air.humidity

/-! ### The controller -/

/-- One test per quantity: heat when it is cold and stop when it is hot; mist when it is dry and
stop when it is humid. Otherwise leave the device as it is. -/
def climateController (devices : Devices) (air : Air) : SetM Devices := do
  let mut { heater, mister } := devices
  if air.temp ≤ 18 then
    heater := .on
  else if 22 ≤ air.temp then
    heater := .off
  if air.humidity ≤ 40 then
    mister := .on
  else if 60 ≤ air.humidity then
    mister := .off
  return { heater, mister }

/-! ### The model -/

/-- The climate control of the greenhouse: the controller is asked whenever the temperature or the
humidity leaves its band. Closedness and coverage of the six bands and totality of the controller
are proved by the defaults. -/
def climateControl : EventTriggeredModel greenhouse (fun _ : Quantity => Band) where
  regions quantity band _ := inBand quantity band
  controller _ devices air _ := climateController devices air

#show_hp climateControl

end CPSLib.Greenhouse
