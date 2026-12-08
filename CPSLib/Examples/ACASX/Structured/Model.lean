import CPSLib.Examples.ACASX.Defs
import CPSLib.Stdlib.Models
import CPSLib.Tactic.ShowHP

/-!
# ACASX (STTT17): the advisory models as hybrid models

The five advisory models of STTT17 as triggered models of `CPSLib.Stdlib.Models`. The safe
regions (`LoSafeFor`, `DelayedSafeFor`, `SafeFor`, `SafeForWithin`, `SafeableFor`) and the
response conditions (`IsSatisfiedLo`, `IsSatisfiedUp`) are those of
`CPSLib.Examples.ACASX.Defs`; only the control loop differs from the paper's programs in
`Direct/Model.lean`.

- There is no context, so `K` is `Unit`.
- The state that evolves is the `Encounter` `(r, h, v)`. Model 2 adds the pilot's remaining
  response delay `d`, Models 4 and 5 the advisory's clock `t`. Both run on across cycles, so they
  are part of the state: the time since the decision is not enough.
- The command is what one cycle fixes: the advisory ACAS X displays and the vertical
  acceleration `a` the pilot flies until the next cycle (`Command`). The pilot's choice is part
  of the decision, as `a := *` follows the advisory choice in every iteration of the paper's
  loop. Model 2's command adds the remaining delay, Models 4 and 5 add the clock; `reset` writes
  it into the state.
- The controller reads its previous command, so keeping the advisory is a decision like any
  other. A new advisory passes the model's safety test, as in the paper.
- Every model is a `TriggeredModel` with one constraint (`ι = Unit`). What it assumes of the
  pilot is the paper's evolution domain: the acceleration follows the advisory
  (`IsSatisfiedLo`, or `ConsistentAdvisory.IsSatisfied` for both targets). Model 2 adds the period
  `ε`, Models 4 and 5 the advisory's horizon. Models 1 and 3 have no time bound: the next cycle
  comes at the latest when the pilot's acceleration stops following the advisory, for example
  when the ownship reaches the upper target of a two-sided advisory. That boundary depends on the
  state, so the models are not time-triggered.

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
  artifact, not the nested loops of Eq. (8). The initial advisory may be kept.
- Following a two-sided advisory needs `alo ≤ aup`: below the lower target the pilot must
  accelerate by at least `alo` and at most `aup`. Models 3 to 5 take it as an argument; the
  artifact of Theorem 4 assumes only `0 < aup`.

The models' controllers always have an answer: ACAS X may keep its advisory, and the pilot can
follow it. The default tactic does not find that answer, because the pilot's acceleration depends
on the state: towards the target below it, `0` at or beyond it. The facts are proved before each
model (`immediateController_total` and the others).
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
def flightPlant (A : Type) (rv : ℝ) : Plant Unit Encounter (Command A) where
  dynamics _ c := flight rv c.a

/-! ## Model 1: Immediate Response -/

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
(see Section 3) -/
def immediate (rp hp rv alo : ℝ) : TriggeredModel (flightPlant Advisory rv) Unit where
  controller _ c encounter _ := immediateController rp hp rv alo c.advisory encounter
  constraints _ _ c encounter _ := c.advisory.IsSatisfiedLo encounter.v c.a alo
  controller_total _ c encounter _ :=
    immediateController_total rp hp rv alo c.advisory encounter

#show_hp immediate

/-! ## Model 2: Delayed Response -/

/-- Model 2's command: Model 1's, and the pilot's remaining response delay from the decision on:
the running countdown if the advisory is kept, `δ` or `δ + ε` if it is new. -/
structure DelayedCommand extends Command Advisory where
  delay : ℝ

/-- The encounter under the pilot's acceleration, and the response delay counting down:
`d' = -1`. (see Eq. (4)) -/
def delayPlant (rv : ℝ) :
    Plant Unit (Encounter × ℝ) DelayedCommand ((Encounter → Encounter) × (ℝ → ℝ)) where
  dynamics _ c := (flight rv c.a, fun _ => -1)

/-- Model 2's cycle. ACAS X keeps the advisory and its countdown, or displays one with a new
delay, `δ`, or `δ + ε` for COC, that is safe after that delay. The pilot accelerates against the
advisory by at most `ad`, and follows it once the delay has run out. (see Eq. (4) and
`safe_delay_implicit.kyx`) -/
def delayedController (rp hp rv alo ad δ ε : ℝ) (advisory : Advisory) (encounter : Encounter)
    (d : ℝ) : SetM DelayedCommand := do
  let mut (advisory, d) := (advisory, d)
  let replace ← choose Bool
  if replace then
    advisory ← choose Advisory
    d ← chooseFrom {δ, δ + ε}
    ensure (advisory.DelayedSafeFor encounter rp hp rv alo ad d)
  let a ← choose ℝ
  unless -ad ≤ advisory.direction.sign * a do abort
  unless 0 ≤ d ∨ advisory.IsSatisfiedLo encounter.v a alo do abort
  return { advisory, a, delay := d }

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
out. (see Section 4) -/
def delayed (rp hp rv alo ad δ : ℝ) (ε : PosReal) : TriggeredModel (delayPlant rv) Unit where
  controller _ c := fun (encounter, delay) _ =>
    delayedController rp hp rv alo ad δ ε c.advisory encounter delay
  reset _ c := fun (encounter, _) => (encounter, c.delay)
  constraints _ _ c := fun (encounter, delay) d =>
    d ≤ (ε : ℝ) ∧ (0 ≤ delay ∨ c.advisory.IsSatisfiedLo encounter.v c.a alo)
  controller_total _ c := fun (encounter, delay) _ =>
    delayedController_total rp hp rv alo ad δ ε c.advisory encounter delay

#show_hp delayed

/-! ## Model 3: Two-Sided Advisories -/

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
(see Section 5.1) -/
def twoSided (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) :
    TriggeredModel (flightPlant ConsistentAdvisory rv) Unit where
  controller _ c encounter _ :=
    twoSidedController rp hp rv alo aup c.advisory encounter
  constraints _ _ c encounter _ := c.advisory.IsSatisfied encounter.v c.a alo aup
  controller_total _ c encounter _ :=
    twoSidedController_total rp hp rv alo aup haup c.advisory encounter

#show_hp twoSided

/-! ## Models 4 and 5: Bounded-Time Safety and Safeability -/

/-- The command of Models 4 and 5: Model 3's, and the advisory's clock from the decision on: the
running clock if the advisory is kept, `0` if it is new. -/
structure ClockedCommand extends Command ConsistentAdvisory where
  clock : ℝ

/-- The encounter under the pilot's acceleration, and the advisory's clock: `t' = 1`.
(see Eq. (8)) -/
def clockedPlant (rv : ℝ) :
    Plant Unit (Encounter × ℝ) ClockedCommand ((Encounter → Encounter) × (ℝ → ℝ)) where
  dynamics _ c := (flight rv c.a, timeODE)

/-- The cycle of Models 4 and 5. ACAS X keeps the advisory and its clock, or displays a
consistent one that passes `Safe` and starts its clock. The pilot picks an acceleration that
follows both targets. (see Eqs. (8) and (9)) -/
def clockedController (alo aup : ℝ) (Safe : Encounter → TwoSidedAdvisory → Prop)
    (advisory : ConsistentAdvisory) (encounter : Encounter) (t : ℝ) :
    SetM ClockedCommand := do
  let mut (advisory, t) := (advisory, t)
  let replace ← choose Bool
  if replace then
    advisory ← choose ConsistentAdvisory
    ensure (Safe encounter advisory.toTwoSidedAdvisory)
    t := 0
  let a ← choose ℝ
  unless advisory.IsSatisfied encounter.v a alo aup do abort
  return { advisory, a, clock := t }

/-- As for Model 3: ACAS X keeps the advisory and its clock, and the pilot follows it. -/
theorem clockedController_total (alo aup : ℝ) (haup : alo ≤ aup)
    (Safe : Encounter → TwoSidedAdvisory → Prop) (advisory : ConsistentAdvisory)
    (encounter : Encounter) (t : ℝ) :
    (SetM.run (clockedController alo aup Safe advisory encounter t)).Nonempty := by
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
    IsClosed {(s, _) : (Encounter × ℝ) × ℝ |
      (match s with
        | (encounter, clock) =>
          limit.includes 0 clock ∧ c.advisory.IsSatisfied encounter.v c.a alo aup) ∧
      True} := by
  cases limit <;> event_closed

/-- The model of Models 4 and 5: an advisory is followed within its horizon `limit`, and a new
one must pass `Safe` at clock `0`. -/
def clocked (rv alo aup : ℝ) (haup : alo ≤ aup) (limit : TimeHorizon)
    (Safe : Encounter → TwoSidedAdvisory → Prop) :
    TriggeredModel (clockedPlant rv) Unit where
  controller _ c := fun (encounter, clock) _ =>
    clockedController alo aup Safe c.advisory encounter clock
  reset _ c := fun (encounter, _) => (encounter, c.clock)
  constraints _ _ c := fun (encounter, clock) _ =>
    limit.includes 0 clock ∧ c.advisory.IsSatisfied encounter.v c.a alo aup
  controller_total _ c := fun (encounter, clock) _ =>
    clockedController_total alo aup haup Safe c.advisory encounter clock
  closed _ _ c := clocked_closed alo aup limit c

#show_hp clocked

/-- Model 4: a new advisory must be safe for its horizon. (see Section 5.2 and
`bounded_implicit.kyx`) -/
def bounded (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (limit : TimeHorizon) :=
  clocked
    (rv := rv)
    (alo := alo)
    (aup := aup)
    (haup := haup)
    (limit := limit)
    (Safe := fun encounter advisory =>
      advisory.SafeForWithin encounter rp hp rv alo aup limit 0)

/-- Model 5: a new advisory must be safeable: safe for `duration`, with a safe follow-up at its
end. (see Section 5.3 and `AcasXSafeable.scala`) -/
def safeable (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (duration : Duration)
    (vloEx vupEx : ℝ) :=
  clocked
    (rv := rv)
    (alo := alo)
    (aup := aup)
    (haup := haup)
    (limit := .bounded duration)
    (Safe := fun encounter advisory =>
      advisory.SafeableFor encounter rp hp rv alo aup duration 0 vloEx vupEx)

end

end ACASX.Structured
