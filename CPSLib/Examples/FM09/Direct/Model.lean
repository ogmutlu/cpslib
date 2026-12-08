import CPSLib.Examples.FM09.Defs

/-!
# Roundabout Collision Avoidance Case Study (FM09): the maneuvers as programs

The paper's NTRM (Fig. 5) and FTRM (Fig. 10), transcribed as programs over the definitions of
`CPSLib.Examples.FM09.Defs`. NTRM is generalized to a fleet of any size: the paper proves it for
up to five aircraft (Section 4.4), and its argument is pairwise. FTRM is the paper's maneuver of
two aircraft (Theorem 1), written over the fleet types with `Fin 2`.
-/

noncomputable section

open CPSLib
open scoped RealInnerProductSpace

namespace FM09.Direct

/-!
## NTRM: instantaneous tangential entry

In the simplified maneuver, all aircraft agree on a center and angular velocity.
They can then turn instantaneously to velocities tangent to the roundabout.
This idealized entry gives the circular-flight safety argument its starting point.
-/

/--
Agree on an arbitrary roundabout center `c` and angular velocity `ω` (Fig. 5).
-/
def agree := do
  let ω ← choose ℝ
  let c ← choose Vec2
  return (ω, c)

/-!
Free flight permits a different angular velocity for each aircraft. Its evolution
domain requires pairwise separation at every time of each continuous segment.
The chosen number of segments is arbitrary and may be zero.
-/

/--
Pairwise separation as the free-flight evolution domain (Figs. 5 and 10).
-/
def domainSeparatedMany {n : ℕ} (p : ℝ) : (Fin n → Vec2) × (Fin n → Vec2) → Prop :=
  fun (x, _d) => SeparatedMany p x

/--
Arbitrarily many free-flight segments with pairwise separation (Fig. 5).
-/
def freeFlight {n : ℕ} (p : ℝ) (x d : Fin n → Vec2) := do
  let mut (x, d) := (x, d)
  let m ← choose ℕ
  for _ in [:m] do
    let ω ← choose (Fin n → ℝ)
    (x, d) ← evolve (flightQODE ω) (domainSeparatedMany p) (x, d)
  return (x, d)

/-!
One NTRM iteration combines free flight, agreement, tangential entry, and circular
flight. The circular phase has no separation constraint in its evolution domain:
its safety must follow from the geometry established by entry.
As with free flight, the number of complete iterations is chosen nondeterministically.
-/

/--
Fleet generalization of NTRM.
-/
def ntrmProg {n : ℕ} (p : ℝ) (x d : Fin n → Vec2) := do
  let mut (x, d) := (x, d)
  let m ← choose ℕ
  for _ in [:m] do
    (x, d) ← freeFlight p x d
    let (ω, c) ← agree -- on angular velocity and roundabout center
    d := entryNtrm ω c x
    -- Circular flight, every aircraft has the same angular velocity
    (x, d) ← evolve (flightQODE (fun _ => ω)) (fun _ => True) (x, d)
  return x

/-!
## FTRM: curved entry, circular flight, and straight exit

FTRM replaces the instantaneous turn with a curved entry. Both aircraft switch
phases together. Negotiation (`agreeFtrm` of `Defs`) must therefore find a common center,
positive radius, and angular velocity compatible with both aircraft.

The circular flight follows the paper's KeYmaera X model (`FTRM.key`): the aircraft circle
for any duration and then exit. Fig. 10 instead circles with `do F(ω) until ExitReady`, and
that loop never ends after an entry: the until-condition becomes true only on states past
the last state the evolution domain admits (`Extra`).
-/

/--
Fleet entry and its radius test, based on `entry` in Fig. 10
-/
def entryFtrm {n : ℕ} (ω r : ℝ) (c : Vec2) (x d : Fin n → Vec2) := do
  let (x, d) ← evolve (flightQODE (fun _ => -ω)) (fun _ => True) (x, d)
  unless ∀ i, ‖x i - c‖ ^ 2 = r ^ 2 do abort
  return (x, d)

structure FtrmResult (n : ℕ) where
  x : Fin n → Vec2
  d : Fin n → Vec2
  r : ℝ

/--
Synchronized FTRM of two aircraft (Fig. 10 and Section 6), with the circle of `FTRM.key`.
The exit phase omits Fig. 10's final far-separation test.
-/
def ftrmProg (p r : ℝ) (x d : Fin 2 → Vec2) : SetM (FtrmResult 2) := do
  let mut (x, d) := (x, d)
  let mut r := r
  let m ← choose ℕ
  for _ in [:m] do
    (x, d) ← freeFlight (far p r) x d
    let (ω, c, r_new) ← agreeFtrm p x d
    r := r_new
    (x, d) ← entryFtrm ω r c x d
    (x, d) ← evolve (flightQODE (fun _ => ω)) (fun _ => True) (x, d) -- circle
    (x, d) ← evolve (flightQODE (ω := fun _ => 0)) (fun _ => True) (x, d) -- exit
  return { x, d, r }

/-!
### Observing intermediate states

A result of `ftrmProg` describes a completed sequence of maneuver iterations.
To state safety during an iteration, `ftrmPrefixProg` exposes five stopping points:

* `k = 0`: after free flight;
* `k = 1`: after negotiation;
* `k = 2`: during entry, before the radius test;
* `k = 3`: during circular flight;
* `k = 4`: during straight exit.

The continuous evolutions allow arbitrary stopping times within their domains.
Thus the entry observation includes prefixes that need not pass the radius test.
-/

/--
FTRM body breakable at intermediate points.
-/
def ftrmPrefixProg (p r : ℝ) (k : Fin 5) (x d : Fin 2 → Vec2) := do
  let (x, d) ← freeFlight (far p r) x d
  if k = 0 then return x
  let (ω, c, r) ← agreeFtrm p x d
  if k = 1 then return x
  let (x, d) ← evolve (flightQODE (fun _ => -ω)) (fun _ => True) (x, d) -- entry
  if k = 2 then return x
  unless ∀ i, ‖x i - c‖ ^ 2 = r ^ 2 do abort
  let (x, d) ← evolve (flightQODE (fun _ => ω)) (fun _ => True) (x, d) -- circle
  if k = 3 then return x
  let (x, _) ← evolve (flightQODE (ω := fun _ => 0)) (fun _ => True) (x, d) --exit
  return x

end FM09.Direct
