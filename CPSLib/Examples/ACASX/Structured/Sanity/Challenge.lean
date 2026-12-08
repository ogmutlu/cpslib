import CPSLib.Examples.ACASX.Structured.Challenge

/-!
# Sanity claims for the ACASX advisory models, as hybrid models

The claims of `Structured/Challenge.lean` say that runs from the safe regions avoid a near mid-air
collision. They would also hold if no new advisory could ever be displayed, or if the models'
safety tests did not matter. Two claims per model rule that out:
- `CanReach`: a new advisory is not dead code. Whenever on a run an advisory passes the model's
  safety test, ACAS X can display it, and the pilot can follow it.
- `ControllerNeeded`: the safety test is needed. Without it (`immediateUnchecked` and the
  others), a run from the safe region ends in an NMAC: ACAS X displays an advisory towards the
  intruder, and the pilot follows it. Models 4 and 5 need a horizon longer than `0` for this.
-/

open CPSLib

namespace ACASX.Structured

noncomputable section

/-! ## Specifications -/

/-- No NMAC in a state of Models 2, 4 and 5: the encounter with its delay or clock. -/
def NoNMACOf (rp hp : ℝ) : Encounter × ℝ → Prop
  | (encounter, _) => NoNMAC rp hp encounter

/-- Model 2's safety test: `advisory` is safe once the new delay `delay` has run out. -/
def DelayedTest (rp hp rv alo ad delay : ℝ) (advisory : Advisory) : Encounter × ℝ → Prop
  | (encounter, _) => advisory.DelayedSafeFor encounter rp hp rv alo ad delay

/-- Model 4's safety test: `advisory` is safe for a whole horizon. -/
def BoundedTest (rp hp rv alo aup : ℝ) (limit : TimeHorizon) (advisory : ConsistentAdvisory) :
    Encounter × ℝ → Prop
  | (encounter, _) => advisory.SafeForWithin encounter rp hp rv alo aup limit 0

/-- Model 5's safety test: `advisory` is safeable for a whole horizon. -/
def SafeableTest (rp hp rv alo aup : ℝ) (duration : Duration) (vloEx vupEx : ℝ)
    (advisory : ConsistentAdvisory) : Encounter × ℝ → Prop
  | (encounter, _) => advisory.SafeableFor encounter rp hp rv alo aup duration 0 vloEx vupEx

/-- Model 1's cycle without the safety test: ACAS X keeps the advisory or displays any other,
and the pilot follows it. -/
def immediateUnchecked (alo : ℝ) : Controller Unit Encounter (Command Advisory) :=
  fun _ c encounter _ => do
    let mut advisory := c.advisory
    let replace ← choose Bool
    if replace then
      advisory ← choose Advisory
    let a ← choose ℝ
    unless advisory.IsSatisfiedLo encounter.v a alo do abort
    return { advisory, a }

/-- Model 2's cycle without the safety test. -/
def delayedUnchecked (alo ad δ ε : ℝ) : Controller Unit (Encounter × ℝ) DelayedCommand :=
  fun _ c (encounter, d) _ => do
    let mut (advisory, d) := (c.advisory, d)
    let replace ← choose Bool
    if replace then
      advisory ← choose Advisory
      d ← chooseFrom {δ, δ + ε}
    let a ← choose ℝ
    unless -ad ≤ advisory.direction.sign * a do abort
    unless 0 ≤ d ∨ advisory.IsSatisfiedLo encounter.v a alo do abort
    return { advisory, a, delay := d }

/-- Model 3's cycle without the safety test. -/
def twoSidedUnchecked (alo aup : ℝ) : Controller Unit Encounter (Command ConsistentAdvisory) :=
  fun _ c encounter _ => do
    let mut advisory := c.advisory
    let replace ← choose Bool
    if replace then
      advisory ← choose ConsistentAdvisory
    let a ← choose ℝ
    unless advisory.IsSatisfied encounter.v a alo aup do abort
    return { advisory, a }

/-- The cycle of Models 4 and 5 without the safety test. -/
def clockedUnchecked (alo aup : ℝ) : Controller Unit (Encounter × ℝ) ClockedCommand :=
  fun _ c (encounter, clock) _ =>
    clockedController alo aup (fun _ _ => True) c.advisory encounter clock

/-! ## Model 1: Immediate Response -/

/-- Whenever on a run `advisory` is safe if followed forever, ACAS X can display it. -/
theorem immediate_canReach_display (rp hp rv alo : ℝ) (hBounds : Bounds rp hp rv alo)
    (advisory : Advisory) :
    (immediate rp hp rv alo).CanReach
      (pre := fun x => x.command.advisory.LoSafeFor x.state rp hp rv alo)
      (trigger := fun x => advisory.LoSafeFor x.state rp hp rv alo)
      (goal := fun x => x.command.advisory = advisory) := sorry

/-- Without its safety test, Model 1 can end in an NMAC. -/
theorem immediate_testNeeded (rp hp rv alo : ℝ) (hBounds : Bounds rp hp rv alo) :
    (immediate rp hp rv alo).ControllerNeeded
      (pre := fun x => x.command.advisory.LoSafeFor x.state rp hp rv alo)
      (post := fun x => NoNMAC rp hp x.state)
      (relaxed := immediateUnchecked alo) := sorry

/-! ## Model 2: Delayed Response -/

/-- Whenever on a run `advisory` is safe after a new delay `delay`, `δ` or `δ + ε`, ACAS X can
display it with that delay. -/
theorem delayed_canReach_display (rp hp rv alo ad δ : ℝ) (ε : PosReal)
    (hBounds : Bounds rp hp rv alo) (advisory : Advisory) (delay : ℝ)
    (hDelay : delay = δ ∨ delay = δ + ε) :
    (delayed rp hp rv alo ad δ ε).CanReach
      (pre := fun x => DelayedRegion rp hp rv alo ad x.command.advisory x.state)
      (trigger := fun x => DelayedTest rp hp rv alo ad delay advisory x.state)
      (goal := fun x => x.command.advisory = advisory ∧ x.command.delay = delay) := sorry

/-- Without its safety test, Model 2 can end in an NMAC. -/
theorem delayed_testNeeded (rp hp rv alo ad δ : ℝ) (ε : PosReal)
    (hBounds : Bounds rp hp rv alo) (had : 0 ≤ ad) :
    (delayed rp hp rv alo ad δ ε).ControllerNeeded
      (pre := fun x => DelayedRegion rp hp rv alo ad x.command.advisory x.state)
      (post := fun x => NoNMACOf rp hp x.state)
      (relaxed := delayedUnchecked alo ad δ ε) := sorry

/-! ## Model 3: Two-Sided Advisories -/

/-- Whenever on a run `advisory` is safe if followed forever, ACAS X can display it. -/
theorem twoSided_canReach_display (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (hBounds : Bounds rp hp rv alo) (advisory : ConsistentAdvisory) :
    (twoSided rp hp rv alo aup haup).CanReach
      (pre := fun x => x.command.advisory.SafeFor x.state rp hp rv alo aup)
      (trigger := fun x => advisory.SafeFor x.state rp hp rv alo aup)
      (goal := fun x => x.command.advisory = advisory) := sorry

/-- Without its safety test, Model 3 can end in an NMAC. -/
theorem twoSided_testNeeded (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (hBounds : Bounds rp hp rv alo) :
    (twoSided rp hp rv alo aup haup).ControllerNeeded
      (pre := fun x => x.command.advisory.SafeFor x.state rp hp rv alo aup)
      (post := fun x => NoNMAC rp hp x.state)
      (relaxed := twoSidedUnchecked alo aup) := sorry

/-! ## Model 4: Bounded-Time Safety -/

/-- Whenever on a run `advisory` is safe for a whole horizon, ACAS X can display it. -/
theorem bounded_canReach_display (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (limit : TimeHorizon) (hBounds : Bounds rp hp rv alo) (advisory : ConsistentAdvisory) :
    (bounded rp hp rv alo aup haup limit).CanReach
      (pre := fun x => BoundedRegion rp hp rv alo aup limit x.command.advisory x.state)
      (trigger := fun x => BoundedTest rp hp rv alo aup limit advisory x.state)
      (goal := fun x => x.command.advisory = advisory ∧ x.command.clock = 0) := sorry

/-- Without its safety test, Model 4 can end in an NMAC, unless the horizon is empty. -/
theorem bounded_testNeeded (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (limit : TimeHorizon)
    (hBounds : Bounds rp hp rv alo) (hLimit : limit ≠ .bounded ⟨0, le_rfl⟩) :
    (bounded rp hp rv alo aup haup limit).ControllerNeeded
      (pre := fun x => BoundedRegion rp hp rv alo aup limit x.command.advisory x.state)
      (post := fun x => NoNMACOf rp hp x.state)
      (relaxed := clockedUnchecked alo aup) := sorry

/-! ## Model 5: Safeability -/

/-- Whenever on a run `advisory` is safeable for a whole horizon, ACAS X can display it. -/
theorem safeable_canReach_display (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (duration : Duration) (vloEx vupEx : ℝ) (hBounds : Bounds rp hp rv alo)
    (advisory : ConsistentAdvisory) :
    (safeable rp hp rv alo aup haup duration vloEx vupEx).CanReach
      (pre := fun x =>
        SafeableRegion rp hp rv alo aup duration vloEx vupEx x.command.advisory x.state)
      (trigger := fun x => SafeableTest rp hp rv alo aup duration vloEx vupEx advisory x.state)
      (goal := fun x => x.command.advisory = advisory ∧ x.command.clock = 0) := sorry

/-- Without its safety test, Model 5 can end in an NMAC, unless the horizon is empty. -/
theorem safeable_testNeeded (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (duration : Duration)
    (vloEx vupEx : ℝ) (hBounds : Bounds rp hp rv alo) (hDuration : 0 < duration.val) :
    (safeable rp hp rv alo aup haup duration vloEx vupEx).ControllerNeeded
      (pre := fun x =>
        SafeableRegion rp hp rv alo aup duration vloEx vupEx x.command.advisory x.state)
      (post := fun x => NoNMACOf rp hp x.state)
      (relaxed := clockedUnchecked alo aup) := sorry

end

end ACASX.Structured
