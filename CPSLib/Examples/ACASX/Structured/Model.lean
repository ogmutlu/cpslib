import CPSLib.Examples.ACASX.Defs
import CPSLib.Stdlib.Models
import CPSLib.Tactic.ShowHP

/-!
# ACASX (STTT17): the advisory models as hybrid models

ACAS X is an airborne collision avoidance system that gives pilots vertical guidance.
The models consider two aircraft: the ownship, equipped with ACAS X, and an intruder that may
collide with it. Advisories request changes to, or maintenance of, the ownship’s
vertical velocity. The models identify the conditions under which an advisory is safe,
i.e. if the aircraft start in those conditions and the pilot follows the advisory as
assumed, a near mid-air collision (NMAC) will be avoided. The models consider head-on
encounters: viewed from above, the aircraft approach each other along the same straight
line, with constant relative horizontal speed.

The case study STTT17 begins with a simple model assuming immediate pilot response,
then progressively extends it to account for response delays, two-sided advisories, and
advisories whose safety depends on a suitable follow-up.

This file writes the five advisory models of STTT17 as triggered models of
`CPSLib.Stdlib.Models`, and explains the idea of each model where it is defined. The safe regions
(`LoSafeFor`, `DelayedSafeFor`, `SafeFor`, `SafeForWithin`, `SafeableFor`) and the response
conditions (`IsSatisfiedLo`, `IsSatisfiedUp`) are in `CPSLib.Examples.ACASX.Defs`, to be consulted
for their definitions; only the control loop differs from the paper's programs in
`Direct/Model.lean`.

Differences from the paper's models (`Direct/Model.lean`):
- The pilot picks only accelerations that follow the advisory at the decision. The paper's
  program picks any `a`, and its evolution has no run when `a` does not follow the advisory, so
  the same runs remain. Without the test a decision could have no flow, and no claim would be
  `Verified`.
- Model 2's domain `d ≤ 0 → compliant` is written `0 ≤ d ∨ compliant`, its closure: a flow
  under a non-compliant acceleration may reach `d = 0`, where the paper's domain stops it just
  before. Triggered models require closed domains, so that no run misses a boundary.
- Model 2's period `ε` is positive; the paper allows `ε = 0`, where no flow has positive length.
- Models 3 to 5 display only consistent two-sided advisories (`ConsistentAdvisory`): the lower
  target does not exceed the upper one in the advisory's direction. A pilot below both targets of
  an inconsistent advisory can follow neither, so the paper's runs end there.
- Models 4 and 5 are one loop that keeps the advisory or selects one and resets the clock, as the
  KYX artifact, not the nested loops of Eq. (8). The initial advisory may be kept.
- Model 5's escapes fly at speeds relative to the advisory's direction (`EscapeSpeeds`), not at
  the KYX artifact's fixed targets `vloEx` and `vupEx`, under which a run can stop in time
  (`Extra/SafeableTimeLock.lean`).
- Following a two-sided advisory needs `alo ≤ aup`: below the lower target the pilot must
  accelerate by at least `alo` and at most `aup`. Models 3 to 5 take it as an argument; the
  KYX artifact of Theorem 4 assumes only `0 < aup`.
-/

open CPSLib

namespace ACASX.Structured

noncomputable section

/-! ## The plant -/

/-- Vertical flight in a head-on encounter: the horizontal separation closes at `rv`, the
ownship climbs at `v` and accelerates at `a`. `r' = -rv`, `h' = -v`, `v' = a`. (see Eq. (1)) -/
def flight (rv a : ℝ) : Encounter → Encounter
  | { v, .. } =>
    { r := -rv
      h := -v
      v := a }

/-- What a cycle fixes until the next one.
- `advisory`: the advisory ACAS X displays.
- `a`: the vertical acceleration the pilot flies. -/
structure Command (A : Type) where
  advisory : A
  a : ℝ

/-- The encounter under the pilot's acceleration. -/
def flightPlant (A : Type) (rv : ℝ) : Plant Encounter (Command A) where
  dynamics _ c := flight rv c.a

/-!
## Model 1: Immediate Response

In this first model, the pilot responds to advisories without delay.
Clear-of-Conflict (COC), which tells the pilot that no action is needed, is not allowed.
The advisory may change during the encounter, but each new advisory must be safe
even if followed forever. (see Section 3)
-/

/-- Model 1's cycle. ACAS X keeps the advisory, or displays one that is safe if followed forever.
Then the pilot picks an acceleration that follows it. (see Eq. (1) and `acasx.kyx`) -/
def immediateController (rp hp rv alo : ℝ) (advisory : Advisory) (encounter : Encounter) :
    SetM (Command Advisory) := do
  let mut advisory := advisory
  let replace ← choose Bool
  if replace then
    advisory ← choose Advisory
    ensure (advisory.LoSafeFor encounter rp hp rv alo)
  let a ← choose ℝ
  unless advisory.IsSatisfiedLo encounter.v a alo do abort
  return { advisory, a }

private theorem sign_mul_sign (direction : Direction) (x : ℝ) :
    direction.sign * (direction.sign * x) = x := by
  cases direction <;> simp [Direction.sign]

/-- ACAS X keeps the advisory, and the pilot accelerates towards its target by `alo`. -/
theorem immediateController_total (rp hp rv alo : ℝ) (advisory : Advisory)
    (encounter : Encounter) :
    (SetM.run (immediateController rp hp rv alo advisory encounter)).Nonempty := by
  unfold immediateController
  refine nonempty_bind_choose_of (a := false) ?_
  dsimp only [Bool.false_eq_true, ↓reduceIte]
  refine nonempty_bind_choose_of (a := advisory.direction.sign * alo) ?_
  rw [ite_eq_left (Or.inr (sign_mul_sign _ _).ge)]
  exact nonempty_pure _

/-- Model 1: the pilot responds at once and follows the advisory until the next cycle.
(see Section 3) Theorem 1 is its claim, `immediate_verified` in `Challenge.lean`. -/
def immediateModel (rp hp rv alo : ℝ) : TriggeredModel (flightPlant Advisory rv) where
  controller _ c encounter _ := immediateController rp hp rv alo c.advisory encounter
  constraints _ _ c encounter _ := c.advisory.IsSatisfiedLo encounter.v c.a alo
  controller_total _ c encounter _ := immediateController_total rp hp rv alo c.advisory encounter

#show_hp immediateModel

/-!
## Model 2: Delayed Response

The model now allows the pilot to respond after a delay of at most `δ`.
Before responding, the ownship may accelerate opposite to the advisory's direction,
with magnitude bounded by `ad`. Once the delay expires, the response condition from
Model 1 applies.

The model also permits COC if there is an advisory that can safely be followed after
the combined system delay `ε` and pilot delay `δ`. Each flight segment lasts at most
`ε`, allowing the system to reconsider its advisory. (see Section 4)
-/

/-- Model 2's command: Model 1's, and the pilot's remaining response delay from the decision on:
the running countdown if the advisory is kept, `δ` or `δ + ε` if it is new. -/
structure DelayedCommand extends Command Advisory where
  delay : ℝ

/-- The state of Model 2: the encounter, and the pilot's remaining response delay. -/
structure DelayedEncounter extends Encounter where
  delay : ℝ
  deriving ODEState

/-- The flight of Model 1, and the response delay counting down: `delay' = -1`. (see Eq. (4)) -/
def delayedFlight (rv a : ℝ) : DelayedEncounter → DelayedEncounter
  | { v, .. } =>
    { r := -rv
      h := -v
      v := a
      delay := -1 }

/-- The encounter under the pilot's acceleration, while the response delay counts down. -/
def delayPlant (rv : ℝ) : Plant DelayedEncounter DelayedCommand where
  dynamics _ c := delayedFlight rv c.a

/-- Model 2's cycle. ACAS X keeps the advisory and its countdown, or displays one with a new
delay, `δ`, or `δ + ε` for COC, that is safe after that delay. The pilot accelerates against the
advisory by at most `ad`, and follows it once the delay has run out. (see Eq. (4) and
`safe_delay_implicit.kyx`) -/
def delayedController (rp hp rv alo ad δ ε : ℝ) (advisory : Advisory) (encounter : Encounter)
    (delay : ℝ) : SetM DelayedCommand := do
  let mut (advisory, delay) := (advisory, delay)
  let replace ← choose Bool
  if replace then
    advisory ← choose Advisory
    delay ← chooseFrom {δ, δ + ε}
    ensure (advisory.DelayedSafeFor encounter rp hp rv alo ad delay)
  let a ← choose ℝ
  unless -ad ≤ advisory.direction.sign * a do abort
  unless 0 ≤ delay ∨ advisory.IsSatisfiedLo encounter.v a alo do abort
  return { advisory, a, delay }

/-- ACAS X keeps the advisory, and the pilot accelerates towards its target by `alo`, and by
more if needed to stay within `ad` of the advisory's direction. -/
theorem delayedController_total (rp hp rv alo ad δ ε : ℝ) (advisory : Advisory)
    (encounter : Encounter) (d : ℝ) :
    (SetM.run (delayedController rp hp rv alo ad δ ε advisory encounter d)).Nonempty := by
  unfold delayedController
  refine nonempty_bind_choose_of (a := false) ?_
  dsimp only [Bool.false_eq_true, ↓reduceIte]
  refine nonempty_bind_choose_of (a := advisory.direction.sign * max alo (-ad)) ?_
  rw [ite_eq_left ((sign_mul_sign _ _).symm ▸ le_max_right _ _),
    ite_eq_left (Or.inr (Or.inr ((sign_mul_sign _ _).symm ▸ le_max_left _ _)))]
  exact nonempty_pure _

/-- Model 2: a cycle at least every `ε`; the pilot follows the advisory once its delay has run
out. (see Section 4) Theorem 2 is its claim, `delayed_verified` in `Challenge.lean`. -/
def delayedModel (rp hp rv alo ad δ : ℝ) (ε : PosReal) : TriggeredModel (delayPlant rv) where
  controller _ c s _ := delayedController rp hp rv alo ad δ ε c.advisory s.toEncounter s.delay
  reset _ c s := { s with delay := c.delay }
  constraints _ _ c s τ := τ ≤ (ε : ℝ) ∧ (0 ≤ s.delay ∨ c.advisory.IsSatisfiedLo s.v c.a alo)
  controller_total _ c s _ :=
    delayedController_total rp hp rv alo ad δ ε c.advisory s.toEncounter s.delay

#show_hp delayedModel

/-!
## Model 3: Two-Sided Advisories

An initial advisory may move the ownship toward the intruder before a later
advisory reverses its direction. For example, the ownship may first climb toward
an intruder above, then receive a downward advisory.

Reasoning about that reversal needs bounds on the position and vertical velocity
reached during the initial climb. Model 1 gives only a lower bound on that motion.
This model adds an upper bound, forming an envelope of possible ownship motion.

This allows more advisories to be accepted, while placing extra limits on the
pilot's response. For example, an upward advisory with an intruder above may be
safe if the upper velocity and acceleration bounds keep the ownship sufficiently
below the intruder while horizontally close. Model 1 may reject that advisory
because it considers only a lower bound on displacement. The minimum response
acceleration bound `alo` is retained; the upper response condition also uses `aup`.

This prepares for later models with follow-up advisories. Here, each advisory
must still be safe if followed forever. (see Section 5.1)
-/

/-- A two-sided advisory a pilot can follow: in its direction, the lower target does not exceed
the upper one. -/
structure ConsistentAdvisory extends TwoSidedAdvisory where
  consistent : direction.sign * lower ≤ direction.sign * upper

/-- The acceleration `a` at climb rate `v` follows both targets of the advisory: towards the
lower target by at least `alo`, and beyond the upper target not at all and before it by at most
`aup`. (see Eq. (5)) -/
@[reducible]
def ConsistentAdvisory.IsSatisfied (advisory : ConsistentAdvisory) (v a alo aup : ℝ) : Prop :=
  advisory.lowerAdvisory.IsSatisfiedLo v a alo ∧ advisory.upperAdvisory.IsSatisfiedUp v a aup

/-- Model 3's cycle. ACAS X keeps the advisory, or displays a consistent one that is safe if
followed forever. The pilot picks an acceleration that follows both targets. (see Eq. (5) and
`acasxtwosided.kyx`) -/
def twoSidedController (rp hp rv alo aup : ℝ) (advisory : ConsistentAdvisory)
    (encounter : Encounter) : SetM (Command ConsistentAdvisory) := do
  let mut advisory := advisory
  let replace ← choose Bool
  if replace then
    advisory ← choose ConsistentAdvisory
    ensure (advisory.SafeFor encounter rp hp rv alo aup)
  let a ← choose ℝ
  unless advisory.IsSatisfied encounter.v a alo aup do abort
  return { advisory, a }

/-- ACAS X keeps the advisory. The pilot flies `0` at or beyond its lower target, and accelerates
towards it by `alo` below it, which keeps the ownship short of the upper target. -/
theorem twoSidedController_total (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (advisory : ConsistentAdvisory) (encounter : Encounter) :
    (SetM.run (twoSidedController rp hp rv alo aup advisory encounter)).Nonempty := by
  unfold twoSidedController
  refine nonempty_bind_choose_of (a := false) ?_
  dsimp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hv : advisory.direction.sign * advisory.lower ≤ advisory.direction.sign * encounter.v
  · refine nonempty_bind_choose_of (a := 0) ?_
    rw [ite_eq_left ⟨Or.inl hv, Or.inr (by simp)⟩]
    exact nonempty_pure _
  · refine nonempty_bind_choose_of (a := advisory.direction.sign * alo) ?_
    rw [ite_eq_left ⟨Or.inr (sign_mul_sign _ _).ge,
      Or.inl ⟨(lt_of_not_ge hv).le.trans advisory.consistent,
        (sign_mul_sign _ _).trans_le haup⟩⟩]
    exact nonempty_pure _

/-- Model 3: the pilot keeps between the lower and the upper target of the advisory.
(see Section 5.1) Theorem 3 is its claim, `twoSided_verified` in `Challenge.lean`. -/
def twoSidedModel (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) :
    TriggeredModel (flightPlant ConsistentAdvisory rv) where
  controller _ c encounter _ :=
    twoSidedController rp hp rv alo aup c.advisory encounter
  constraints _ _ c encounter _ := c.advisory.IsSatisfied encounter.v c.a alo aup
  controller_total _ c encounter _ :=
    twoSidedController_total rp hp rv alo aup haup c.advisory encounter

#show_hp twoSidedModel

/-!
## Models 4 and 5: Bounded-Time Safety and Safeability

Models 4 and 5 share one hybrid program with a clock, `clockedModel`. They differ only in the test a
new advisory must pass.

Model 4 allows advisories that are safe only for a bounded time. A clock records
how long the current advisory has been followed. The same advisory may span several
flight segments, but the clock is not reset between them. To continue beyond the
horizon, the system must select an advisory and reset the clock.

Bounded-time safety alone does not ensure a safe follow-up exists at the horizon.
It is a building block for the safeable model below. (see Section 5.2)
-/

/-- The command of Models 4 and 5: Model 3's, and the advisory's clock from the decision on: the
running clock if the advisory is kept, `0` if it is new. -/
structure ClockedCommand extends Command ConsistentAdvisory where
  clock : ℝ

/-- The state of Models 4 and 5: the encounter, and how long the advisory has been displayed. -/
structure ClockedEncounter extends Encounter where
  clock : ℝ
  deriving ODEState

/-- The flight of Model 1, and the advisory's clock: `clock' = 1`. (see Eq. (8)) -/
def clockedFlight (rv a : ℝ) : ClockedEncounter → ClockedEncounter
  | { v, .. } =>
    { r := -rv
      h := -v
      v := a
      clock := 1 }

/-- The encounter under the pilot's acceleration, while the advisory's clock runs. -/
def clockedPlant (rv : ℝ) : Plant ClockedEncounter ClockedCommand where
  dynamics _ c := clockedFlight rv c.a

/-- The cycle of Models 4 and 5. ACAS X keeps the advisory and its clock, or displays a
consistent one that passes `Safe` and starts its clock. The pilot picks an acceleration that
follows both targets. (see Eqs. (8) and (9)) -/
def clockedController (alo aup : ℝ) (Safe : Encounter → TwoSidedAdvisory → Prop)
    (advisory : ConsistentAdvisory) (encounter : Encounter) (clock : ℝ) :
    SetM ClockedCommand := do
  let mut (advisory, clock) := (advisory, clock)
  let replace ← choose Bool
  if replace then
    advisory ← choose ConsistentAdvisory
    ensure (Safe encounter advisory.toTwoSidedAdvisory)
    clock := 0
  let a ← choose ℝ
  unless advisory.IsSatisfied encounter.v a alo aup do abort
  return { advisory, a, clock }

/-- As for Model 3: ACAS X keeps the advisory and its clock, and the pilot follows it. -/
theorem clockedController_total (alo aup : ℝ) (haup : alo ≤ aup)
    (Safe : Encounter → TwoSidedAdvisory → Prop) (advisory : ConsistentAdvisory)
    (encounter : Encounter) (clock : ℝ) :
    (SetM.run (clockedController alo aup Safe advisory encounter clock)).Nonempty := by
  unfold clockedController
  refine nonempty_bind_choose_of (a := false) ?_
  dsimp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hv : advisory.direction.sign * advisory.lower ≤ advisory.direction.sign * encounter.v
  · refine nonempty_bind_choose_of (a := 0) ?_
    rw [ite_eq_left ⟨Or.inl hv, Or.inr (by simp)⟩]
    exact nonempty_pure _
  · refine nonempty_bind_choose_of (a := advisory.direction.sign * alo) ?_
    rw [ite_eq_left ⟨Or.inr (sign_mul_sign _ _).ge,
      Or.inl ⟨(lt_of_not_ge hv).le.trans advisory.consistent,
        (sign_mul_sign _ _).trans_le haup⟩⟩]
    exact nonempty_pure _

/-- The evolution domain of Models 4 and 5 is closed. The default tactic does not split on the
horizon `limit`. -/
theorem clocked_closed (alo aup : ℝ) (limit : TimeHorizon) (c : ClockedCommand) :
    IsClosed {(s, _) : ClockedEncounter × ℝ |
      (limit.includes 0 s.clock ∧ c.advisory.IsSatisfied s.v c.a alo aup) ∧ True} := by
  cases limit <;> event_closed

/-- The model of Models 4 and 5: an advisory is followed within its horizon `limit`, and a new
one must pass `Safe` at clock `0`. -/
def clockedModel (rv alo aup : ℝ) (haup : alo ≤ aup) (limit : TimeHorizon)
    (Safe : Encounter → TwoSidedAdvisory → Prop) : TriggeredModel (clockedPlant rv) where
  controller _ c s _ := clockedController alo aup Safe c.advisory s.toEncounter s.clock
  reset _ c s := { s with clock := c.clock }
  constraints _ _ c s _ := limit.includes 0 s.clock ∧ c.advisory.IsSatisfied s.v c.a alo aup
  controller_total _ c s _ :=
    clockedController_total alo aup haup Safe c.advisory s.toEncounter s.clock
  closed _ _ c := clocked_closed alo aup limit c

#show_hp clockedModel

/-!
### Model 4: Bounded-Time Safety

A new advisory must be safe for its horizon (`SafeForWithin`).
-/

/-- Model 4: a new advisory must be safe for its horizon. (see Section 5.2 and
`bounded_implicit.kyx`) Theorem 4 is its claim, `bounded_safe` in `Challenge.lean`. -/
def boundedModel (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (limit : TimeHorizon) :=
  clockedModel
    (rv := rv)
    (alo := alo)
    (aup := aup)
    (haup := haup)
    (limit := limit)
    (Safe := fun encounter advisory =>
      advisory.SafeForWithin encounter rp hp rv alo aup limit 0)

/-!
### Model 5: Safeability

An advisory that is safe for a bounded time may leave the ownship without a safe
action when that time ends. Safeability adds the requirement that a safe follow-up
remains available at the horizon. That follow-up must be safe for an unlimited time.

The check considers the position and vertical velocity the ownship can reach
at the horizon, using lower and upper bounds in the current advisory's direction.

The lower branch protects against an intruder on the opposite side of that direction.
The lower bounds describe the least displacement and vertical velocity in the
advisory's direction, which is the worst case for moving away. It checks whether a
strengthening, the same direction at the escape speed `strengthen`, can safely continue moving
away. For an upward advisory, this means strengthening the climb away from an
intruder below.

The upper branch protects against an intruder on the same side as the advisory's
direction. The upper bounds describe the greatest displacement and vertical velocity
in that direction, which is the worst case for reversing away from the intruder.
It checks whether a reversal, the opposite direction at the escape speed `reverse`, can safely
move away. For an upward advisory, this means reversing downward to avoid an
intruder above.

If either branch provides bounded-time safety and a safe follow-up, the encounter
lies in the safeable region. The ownship can then switch to an appropriate advisory
at the horizon instead of being left without a safe continuation.
(see Section 5.3 and Figs. 11–12)

The escape speeds are relative to the advisory's direction (`EscapeSpeeds`), as ACAS X states its
escapes: "strengthen" climbs harder after a climb and descends harder after a descent. The `.kyx`
KYX artifact fixes the two targets as vertical speeds shared by both directions (`vloEx`, `vupEx`).
Then for one direction the strengthening is weaker than the reversal that led to it, and a run can
stop in time (`Extra/SafeableTimeLock.lean`). With relative speeds and `reverse ≤ strengthen`, the
escape promised at the end of a horizon is safeable itself, so it can always be displayed.
-/

/-- Model 5: a new advisory must be safeable: safe for `duration`, with a safe follow-up at its
end, at the escape speeds `escape`. (see Section 5.3 and `AcasXSafeable.scala`) Theorem 5 is its
claim, `safeable_verified` in `Challenge.lean`. -/
def safeableModel (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (duration : Duration)
    (escape : EscapeSpeeds) :=
  clockedModel
    (rv := rv)
    (alo := alo)
    (aup := aup)
    (haup := haup)
    (limit := .bounded duration)
    (Safe := fun encounter advisory =>
      advisory.SafeableWith encounter rp hp rv alo aup duration 0 escape)

end

end ACASX.Structured
