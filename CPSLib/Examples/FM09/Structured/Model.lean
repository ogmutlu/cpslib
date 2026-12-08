import CPSLib.Examples.FM09.Defs
import CPSLib.Stdlib.Models
import CPSLib.Tactic.ShowHP

/-!
# Roundabout Collision Avoidance Case Study (FM09): the maneuvers as hybrid models

FM09's NTRM (Fig. 5) as a triggered model of `CPSLib.Stdlib.Models`, the maneuver of
`Direct/Model.lean`'s `ntrmProg` for a fleet of any size.

- The context is the pilots' turn rates in free flight (`TurnRates`). The environment sets them
  before every decision: in free flight the pilots steer, not the controller.
- The command is the controller's advisory (`NtrmAdvisory`): fly freely, or fly a roundabout
  with a center and an angular velocity, which the controller chooses freely as the paper's
  `agree` does.
- Choosing a roundabout turns every velocity tangential at once (`entryNtrm`, the paper's
  `entryn`): the reset of the model.
- The flow is the fleet's flight. In free flight every aircraft turns at its pilot's rate, inside
  the paper's evolution domain of pairwise separation; in the roundabout all turn at its angular
  velocity, without a domain.

One iteration of the paper's loop, `free; agree; entryn; circ`, is two cycles here: a free-flight
cycle and a roundabout cycle. The paper's free flight is a loop of segments, each with new turn
rates; here every segment is a cycle of its own. A run may stop after any cycle and any flow
may stop at any time, so the model's runs are the paper's runs and all their intermediate states.

The model is a `TriggeredModel` with a single constraint (`ι = Unit`) that reads the advisory:
the evolution domain of free flight is not one of a roundabout. It is not an
`EventTriggeredModel`, whose regions read only the state and let a flow continue beyond a
boundary.

FTRM (Fig. 10) is a second triggered model, for two aircraft only, as in the paper's Theorem 1
and its synchronous instantiation (Fig. 14). Its advisory is the phase of the
maneuver (`FtrmAdvisory`): free flight, or the entry, circle or exit of a negotiated roundabout.
Each phase is a flow of its own, and a decision moves to the next phase (`nextPhase`) once its
test passes: the entry's radius test, and the exit's far separation before free flight. The
circle may end at any time, as in the authors' `FTRM.key`. The paper's circle,
`do F(ω) until ExitReady`, can never end after an entry (`Extra`). As in NTRM, a run may stop
after any cycle, so the model's runs contain all intermediate states of the paper's runs.
-/

noncomputable section

open CPSLib

namespace FM09.Structured

/-- The pilots' turn rates in free flight, one per aircraft (Section 4.1: `ω` and `ρ`). -/
abbrev TurnRates (n : ℕ) := Fin n → ℝ

/-! ## NTRM: instantaneous tangential entry -/

/-- NTRM's advisory (Fig. 5): fly freely, or fly the roundabout around the center `c` with the
angular velocity `ω`. -/
inductive NtrmAdvisory
  | free
  | roundabout (ω : ℝ) (c : Vec2)
deriving Inhabited

/-- The fleet's flight (Section 4.1): in free flight every aircraft turns at its pilot's rate,
in the roundabout all turn at its angular velocity (`circ`). -/
def ntrmPlant (n : ℕ) : Plant (TurnRates n) (xd n) NtrmAdvisory where
  dynamics turn advisory := match advisory with
    | .free => flightQODE turn
    | .roundabout ω _ => flightQODE (fun _ => ω)

/-- NTRM (Fig. 5) for a fleet of `n` aircraft with protected distance `p`:
- `environment`: the pilots choose their turn rates (`free`).
- `controller`: fly freely, or agree on any roundabout (`agree`).
- `reset`: entering a roundabout turns every velocity tangential to it (`entryn`).
- `constraints`: free flight stays pairwise separated, the paper's evolution domain; the
  roundabout has none (`circ`). -/
def ntrm (p : ℝ) (n : ℕ) : TriggeredModel (ntrmPlant n) Unit where
  environment _ _ := choose (TurnRates n)
  controller _ _ _ _ :=
    (return .free)
      <|>
    (do
      let ω ← choose ℝ
      let c ← choose Vec2
      return .roundabout ω c)
  reset _ advisory s := match advisory, s with
    | .free, s => s
    | .roundabout ω c, (x, _) => (x, entryNtrm ω c x)
  constraints _ _ advisory s _ := match advisory, s with
    | .free, (x, _) => SeparatedMany p x
    | .roundabout _ _, _ => True

#show_hp ntrm

/-! ## FTRM: flyable entry, circle and exit -/

/-- A negotiated roundabout (Fig. 10, `agree`): angular velocity `ω`, radius `r` and center `c`. -/
structure Roundabout where
  ω : ℝ
  r : ℝ
  c : Vec2

/-- FTRM's advisory, the phase of the maneuver (Fig. 10). Free flight carries the radius of the
last roundabout, since the far separation of that radius is its evolution domain. -/
inductive FtrmAdvisory
  | free (r : ℝ)
  | entry (rb : Roundabout)
  | circle (rb : Roundabout)
  | exit (rb : Roundabout)
deriving Inhabited

/-- The flight of two aircraft (Section 4.1) in each phase: in free flight each turns at its
pilot's rate, in the entry both turn at `-ω` (`entry`), on the circle at `ω` (`circ`), and the
exit is straight (`exit`). -/
def ftrmPlant : Plant (TurnRates 2) (xd 2) FtrmAdvisory where
  dynamics turn advisory := match advisory with
    | .free _ => flightQODE turn
    | .entry ⟨ω, _, _⟩ => flightQODE (fun _ => -ω)
    | .circle ⟨ω, _, _⟩ => flightQODE (fun _ => ω)
    | .exit _ => flightQODE (fun _ => 0)

/-- The negotiation of `agree` (Fig. 10, `agreeFtrm` of `Defs`): a center, a radius and an
angular velocity that both aircraft can fly. The entry starts at once. -/
def negotiate (p : ℝ) (x d : Fin 2 → Vec2) : SetM FtrmAdvisory := do
  let (ω, c, r) ← agreeFtrm p x d
  return .entry ⟨ω, r, c⟩

/-- The next phase of FTRM (Fig. 10). Free flight negotiates a roundabout (`agree`). The entry
becomes the circle once both aircraft are on the roundabout (`entry`'s radius test). The circle
may end at any time (`circ` of `FTRM.key`). The exit negotiates a new roundabout, or returns to
free flight once the aircraft are far apart (`exit`'s test `?S(f)`). -/
def nextPhase (p : ℝ) (advisory : FtrmAdvisory) (s : xd 2) : SetM FtrmAdvisory :=
  match advisory, s with
  | .free _, (x, d) => negotiate p x d
  | .entry ⟨ω, r, c⟩, (x, _) => do
      unless ∀ i, ‖x i - c‖ ^ 2 = r ^ 2 do abort
      return .circle ⟨ω, r, c⟩
  | .circle rb, _ => return .exit rb
  | .exit ⟨_, r, _⟩, (x, d) =>
      negotiate p x d
        <|>
      (do
        unless SeparatedMany (far p r) x do abort
        return .free r)

/-- FTRM (Fig. 10) for two aircraft with protected distance `p`:
- `environment`: the pilots choose their turn rates for free flight (`free`).
- `controller`: keep the phase, or go on to the next one (`nextPhase`).
- `constraints`: free flight stays far apart, the paper's evolution domain. The phases of the
  roundabout have none. -/
def ftrm (p : ℝ) : TriggeredModel ftrmPlant Unit where
  environment _ _ := choose (TurnRates 2)
  controller _ advisory s _ :=
    (return advisory)
      <|>
    nextPhase p advisory s
  constraints _ _ advisory s _ := match advisory, s with
    | .free r, (x, _) => SeparatedMany (far p r) x
    | .entry _, _ => True
    | .circle _, _ => True
    | .exit _, _ => True

#show_hp ftrm

end FM09.Structured
