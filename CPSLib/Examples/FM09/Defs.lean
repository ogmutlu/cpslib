import CPSLib.Core.ODE
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Roundabout Collision Avoidance Case Study (FM09): shared definitions

The FM09 case study (Platzer and Clarke, *Formal Verification of Curved Flight Collision
Avoidance Maneuvers*, FM 2009) separates a roundabout maneuver into free flight, negotiation,
entry, circular flight, and exit. It first models NTRM (non-flyable tangential roundabout
maneuver), whose entry changes velocity instantaneously, then FTRM (fully flyable tangential
roundabout maneuver), whose entry follows curved flight.

This file holds what both formulations of the case study use: planar positions and velocities,
separation, the flight equations of a fleet, the entry geometry, and the two maneuver steps that
both formulations take as they are (NTRM's tangential entry, FTRM's negotiation).
- `Direct/`: the paper's NTRM (Fig. 5) for a fleet of any size, and FTRM (Fig. 10) for two
  aircraft, transcribed as programs.
- `Structured/`: the same maneuvers as hybrid models of `CPSLib.Stdlib.Models`.

The paper proves NTRM for up to five aircraft (Section 4.4) and FTRM for two (Theorem 1, Fig. 10).
Its feasibility analysis of negotiation (Appendix A.6) needs every pair of flight paths to cross
at more than 117.5°, which no more than three aircraft around one center can meet.
-/

noncomputable section

open CPSLib
open scoped RealInnerProductSpace

namespace FM09

/-!
## Positions, velocities, and separation

An aircraft has a planar position and a planar velocity. For a fleet of size `n`,
these are functions `x d : Fin n → Vec2`. The protected distance `p` describes
the separation to maintain. Flyable entry uses the larger initial margin
`far p r`, which also depends on the negotiated roundabout radius `r`.
-/

abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/--
Safe planar separation `S(p)` of two aircraft (Eq. (1)).
-/
@[reducible]
def Separated (p : ℝ) (x y : Vec2) : Prop := p ^ 2 ≤ ‖x - y‖ ^ 2

/--
The perpendicular of a vector, a counterclockwise quarter-turn.
Used in the flight equations of Section 4.1.
-/
@[simp] def perp (v : Vec2) : Vec2 := !₂[-v 1, v 0]

/--
Far separation. (Eq. (8))
-/
noncomputable def far (p r : ℝ) : ℝ := √2 * (p + (2 / 3) * Real.pi * r)

/--
Pairwise planar separation for the fleet.
-/
@[reducible]
def SeparatedMany {n : ℕ} (p : ℝ) (x : Fin n → Vec2) : Prop :=
  ∀ i j, i ≠ j → Separated p (x i) (x j)

/--
Type of `x : Fin n → Vec2` (planar position for each aircraft) and
`d : Fin n → Vec2` (planar velocity for each aircraft)
-/
abbrev xd (n : ℕ) := (Fin n → Vec2) × (Fin n → Vec2)

/--
Simultaneous planar flight QODE, generalizing the two aircraft ODE from Section 4.1.
The QODE says: `∀ i : x(i)' = d(i)` and `∀ i : d(i)' = ω(i) • perp(d(i))`.
-/
def flightQODE {n : ℕ} (ω : Fin n → ℝ) : xd n → xd n
  | (_x, d) => (d, fun i => ω i • perp (d i))

/-!
## NTRM: instantaneous tangential entry
-/

/--
Instantaneous tangential entry (Fig. 5 and Eq. (2)), generalized to a fleet.
Returns a function assigning a linear velocity vector for all aircrafts.
-/
def entryNtrm {n : ℕ} (ω : ℝ) (c : Vec2) (x : Fin n → Vec2) : Fin n → Vec2 :=
  fun i => ω • perp (x i - c)

/-!
## FTRM: negotiating the entry geometry

Condition `C` requires every aircraft to be exactly `√3 * r` away from the common center
`c` and heading directly toward it. Formally, each aircraft has some `l ≥ 0` such that
`x i + l • d i = c`. The value of `l` may differ between aircraft. Negotiation
additionally checks that all aircraft are sufficiently far apart and that each aircraft’s
speed equals `r * |ω|`, as required for circular flight with radius `r` and angular
velocity `ω`.
-/

/--
Equal linear speeds, generalizing the FTRM assumption in Fig. 10 to a fleet.
-/
def EqualSpeeds {n : ℕ} (d : Fin n → Vec2) : Prop := ∀ i j, ‖d i‖ = ‖d j‖

/--
Fleet entry geometry condition `C` for the common center `c` and radius `r`
(Fig. 10, Eq. (3)).
-/
def ConditionC {n : ℕ} (r : ℝ) (c : Vec2) (x d : Fin n → Vec2) : Prop :=
  ∀ i, ‖x i - c‖ = √3 * r ∧ ∃ l ≥ (0 : ℝ), x i + l • d i = c

/--
Fleet negotiation, based on `agree` in Fig. 10, with speed compatibility
checked for every aircraft.
-/
def agreeFtrm {n : ℕ} (p : ℝ) (x d : Fin n → Vec2) := do
  let c ← choose Vec2
  let r ← chooseFrom {r : ℝ | r > 0}
  ensure (ConditionC r c x d)
  unless SeparatedMany (far p r) x do abort
  let ω ← choose ℝ
  unless ∀ i, (r * ω) ^ 2 = ‖d i‖ ^ 2 do abort
  return (ω, c, r)

end FM09
