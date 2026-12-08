import CPSLib.Examples.FM09.Structured.Challenge

/-!
# Roundabout Collision Avoidance Case Study (FM09): sanity claims of the hybrid models

The claims of `Structured/Challenge.lean` say that no run brings two aircraft too close. They
would also hold if a roundabout could never be entered or left, or if FTRM's tests did not
matter. The claims here rule that out:
- A `CanReach` claim shows that NTRM's roundabout is not dead code: whenever on a run, the fleet
  can still enter a roundabout.
- Two `CanReach` claims show that FTRM's guarded decisions can be taken: a negotiated roundabout
  leads through the entry's radius test to the circle, and the circle leads through the exit's
  test of far separation back to free flight.
- `ControllerNeeded` shows that `agree`'s test of far separation is needed for safety.
-/

noncomputable section

open CPSLib

namespace FM09.Structured

/-! ## Specifications -/

/-- The fleet flies a roundabout. -/
def InRoundabout (n : ℕ) : Config (TurnRates n) NtrmAdvisory (xd n) → Prop
  | ⟨_, .roundabout _ _, _, _⟩ => True
  | ⟨_, .free, _, _⟩ => False

/-- The controller can negotiate a roundabout: in free flight or in the exit, some roundabout
passes the tests of `agree` (`agreeFtrm`). -/
def CanNegotiate (p : ℝ) : Config (TurnRates 2) FtrmAdvisory (xd 2) → Prop
  | ⟨_, .free _, (x, d), _⟩ => (SetM.run (agreeFtrm p x d)).Nonempty
  | ⟨_, .exit _, (x, d), _⟩ => (SetM.run (agreeFtrm p x d)).Nonempty
  | ⟨_, .entry _, _, _⟩ => False
  | ⟨_, .circle _, _, _⟩ => False

/-- The aircraft fly free. -/
def InFree : Config (TurnRates 2) FtrmAdvisory (xd 2) → Prop
  | ⟨_, .free _, _, _⟩ => True
  | ⟨_, .entry _, _, _⟩ => False
  | ⟨_, .circle _, _, _⟩ => False
  | ⟨_, .exit _, _, _⟩ => False

/-- The aircraft circle the roundabout. -/
def InCircle : Config (TurnRates 2) FtrmAdvisory (xd 2) → Prop
  | ⟨_, .circle _, _, _⟩ => True
  | ⟨_, .free _, _, _⟩ => False
  | ⟨_, .entry _, _, _⟩ => False
  | ⟨_, .exit _, _, _⟩ => False

/-! ## A relaxed controller -/

/-- `negotiate` with separation `p` in place of far separation in the tests of `agree`. -/
def negotiateNear (p : ℝ) (x d : Fin 2 → Vec2) : SetM FtrmAdvisory := do
  let c ← choose Vec2
  let r ← chooseFrom {r : ℝ | r > 0}
  ensure (ConditionC r c x d)
  unless SeparatedMany p x do abort
  let ω ← choose ℝ
  unless ∀ i, (r * ω) ^ 2 = ‖d i‖ ^ 2 do abort
  return .entry ⟨ω, r, c⟩

/-- FTRM's controller, which may also negotiate a roundabout with separation `p` only
(`negotiateNear`), wherever FTRM negotiates. -/
def nearController (p : ℝ) : Controller (TurnRates 2) (xd 2) FtrmAdvisory :=
  fun k advisory s t =>
    (ftrm p).controller k advisory s t
      <|>
    match advisory, s with
      | .free _, (x, d) => negotiateNear p x d
      | .exit _, (x, d) => negotiateNear p x d
      | .entry _, _ => abort
      | .circle _, _ => abort

/-! ## NTRM -/

/-- The roundabout is not dead code: on every run from a separated fleet, the fleet can go on
to fly a roundabout. -/
theorem ntrm_canReach_roundabout (p : ℝ) (n : ℕ) :
    (ntrm p n).CanReach (Separation n p) (fun _ => True) (InRoundabout n) := sorry

/-! ## FTRM -/

/-- The entry is not dead code: whenever the controller can negotiate a roundabout on a run from
free flight, the run can go on through the entry and its radius test to the circle. -/
theorem ftrm_canReach_circle (p : ℝ) (hp : 0 < p) :
    (ftrm p).CanReach (FtrmStart p) (CanNegotiate p) InCircle := sorry

/-- The exit is not dead code: whenever the aircraft circle on a run from free flight, the run can
go on through the exit and its test of far separation to free flight. -/
theorem ftrm_canReach_free (p : ℝ) (hp : 0 < p) :
    (ftrm p).CanReach (FtrmStart p) InCircle InFree := sorry

/-- `agree` needs far separation (Fig. 4b): if it accepts separation `p` (`nearController`), two
aircraft head-on can negotiate a roundabout whose entry brings them closer than `p`. -/
theorem ftrm_farSeparationNeeded (p : ℝ) (hp : 0 < p) :
    (ftrm p).ControllerNeeded (FtrmStart p) (Separation 2 p) (nearController p) := sorry

end FM09.Structured
