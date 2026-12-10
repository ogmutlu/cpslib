import CPSLib.Examples.ACASX.Structured.Model

/-!
# Claims for the ACASX advisory models, as hybrid models

Models 1, 2, 3 and 5 are `Verified` from their safe regions: runs avoid a near mid-air
collision and stay in the region (safety), every run can go on in time (continuation), and the
precondition and postcondition are not trivial. The pre- and postconditions are those of the
paper's theorems as the KYX artifacts state them (`Direct/Challenge.lean`).

Model 4 is claimed safe only. When an advisory's horizon ends, the controller must display a new
advisory that passes the model's test for a whole horizon, and there need not be one: the run
then cannot get past that time. Model 5, the paper's repair, accepts only advisories with a safe
follow-up at the end of their horizon. It is `Verified` when its escapes fly at speeds relative
to the advisory's direction, a reversal no faster than a strengthening, and its horizon is
positive: the follow-up then passes Model 5's own test. With the KYX artifact's fixed escape targets
a run of Model 5 can stop in time (`Extra/SafeableTimeLock.lean`).

`Sanity/Challenge.lean` adds, for every model, that a new advisory can be displayed (`CanReach`)
and that the model's safety test is needed (`ControllerNeeded`).
-/

open CPSLib

namespace ACASX.Structured

noncomputable section

/-! ## Specifications -/

/-- No near mid-air collision: the intruder is horizontally farther than `rp` or vertically
farther than `hp` from the ownship. -/
def NoNMAC (rp hp : ℝ) : Encounter → Prop
  | { r, h, .. } => rp < |r| ∨ hp < |h|

/-- Model 2's region: `advisory` is safe once the remaining response delay has run out. -/
def DelayedRegion (rp hp rv alo ad : ℝ) (advisory : Advisory) : DelayedEncounter → Prop
  | ⟨encounter, delay⟩ => advisory.DelayedSafeFor encounter rp hp rv alo ad delay

/-- Model 2's postcondition: no NMAC, and the encounter is in Model 2's region. -/
def DelayedSafe (rp hp rv alo ad : ℝ) (advisory : Advisory) : DelayedEncounter → Prop
  | ⟨encounter, delay⟩ =>
    NoNMAC rp hp encounter ∧ advisory.DelayedSafeFor encounter rp hp rv alo ad delay

/-- Model 4's region: the clock is within the horizon, and `advisory` is safe for the rest of
it. -/
def BoundedRegion (rp hp rv alo aup : ℝ) (limit : TimeHorizon) (advisory : ConsistentAdvisory) :
    ClockedEncounter → Prop
  | ⟨encounter, clock⟩ =>
    limit.includes 0 clock ∧ advisory.SafeForWithin encounter rp hp rv alo aup limit clock

/-- Model 4's postcondition: no NMAC, and the encounter is in Model 4's region. -/
def BoundedSafe (rp hp rv alo aup : ℝ) (limit : TimeHorizon) (advisory : ConsistentAdvisory) :
    ClockedEncounter → Prop
  | ⟨encounter, clock⟩ =>
    NoNMAC rp hp encounter ∧ limit.includes 0 clock ∧
      advisory.SafeForWithin encounter rp hp rv alo aup limit clock

/-- Model 5's region: the clock is within the horizon, and `advisory` is safeable for the rest
of it at the escape speeds `escape`. -/
def SafeableRegion (rp hp rv alo aup : ℝ) (duration : Duration) (escape : EscapeSpeeds)
    (advisory : ConsistentAdvisory) : ClockedEncounter → Prop
  | ⟨encounter, clock⟩ =>
    clock ≤ duration.val ∧
      advisory.SafeableWith encounter rp hp rv alo aup duration clock escape

/-- Model 5's postcondition: no NMAC, and the encounter is in Model 5's region. -/
def SafeableSafe (rp hp rv alo aup : ℝ) (duration : Duration) (escape : EscapeSpeeds)
    (advisory : ConsistentAdvisory) : ClockedEncounter → Prop
  | ⟨encounter, clock⟩ =>
    NoNMAC rp hp encounter ∧ clock ≤ duration.val ∧
      advisory.SafeableWith encounter rp hp rv alo aup duration clock escape

/-! ## Model 1: Immediate Response -/

/-- Theorem 1 as a verified claim: immediate response avoids an NMAC and keeps the advisory safe
if followed forever. (see `acasx.kyx`) -/
theorem immediate_verified (rp hp rv alo : ℝ) (hBounds : Bounds rp hp rv alo) :
    (immediateModel rp hp rv alo).Verified
      (pre := fun x => x.command.advisory.LoSafeFor x.state rp hp rv alo)
      (post := fun x =>
        NoNMAC rp hp x.state ∧ x.command.advisory.LoSafeFor x.state rp hp rv alo) where
  safe := sorry
  timeLockFree := sorry
  nontrivial := sorry

/-! ## Model 2: Delayed Response -/

/-- Theorem 2 as a verified claim: delayed response avoids an NMAC and keeps the advisory safe
after the remaining delay. (see `safe_delay_implicit.kyx`) -/
theorem delayed_verified (rp hp rv alo ad δ : ℝ) (ε : PosReal) (hBounds : Bounds rp hp rv alo) :
    (delayedModel rp hp rv alo ad δ ε).Verified
      (pre := fun x => DelayedRegion rp hp rv alo ad x.command.advisory x.state)
      (post := fun x => DelayedSafe rp hp rv alo ad x.command.advisory x.state) where
  safe := sorry
  timeLockFree := sorry
  nontrivial := sorry

/-! ## Model 3: Two-Sided Advisories -/

/-- Theorem 3 as a verified claim: two-sided response avoids an NMAC from a safe two-sided
advisory. (see `acasxtwosided.kyx`) -/
theorem twoSided_verified (rp hp rv alo aup : ℝ) (haup : alo ≤ aup)
    (hBounds : Bounds rp hp rv alo) :
    (twoSidedModel rp hp rv alo aup haup).Verified
      (pre := fun x => x.command.advisory.SafeFor x.state rp hp rv alo aup)
      (post := fun x => NoNMAC rp hp x.state) where
  safe := sorry
  timeLockFree := sorry
  nontrivial := sorry

/-! ## Model 4: Bounded-Time Safety -/

/-- Theorem 4 as a safety claim: bounded-time response avoids an NMAC and keeps the advisory safe
for the rest of its horizon. It is not `Verified`: see the module doc.
(see `bounded_implicit.kyx`) -/
theorem bounded_safe (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (limit : TimeHorizon)
    (hBounds : Bounds rp hp rv alo) :
    ∀ x, BoundedRegion rp hp rv alo aup limit x.command.advisory x.state →
      ∀ y ∈ SetM.run ((boundedModel rp hp rv alo aup haup limit).program x),
        BoundedSafe rp hp rv alo aup limit y.command.advisory y.state := sorry

/-! ## Model 5: Safeability -/

/-- Theorem 5 as a verified claim: safeable response avoids an NMAC and keeps the advisory
safeable for the rest of its horizon, and every run goes on in time. It needs a positive horizon
and a reversal no faster than a strengthening. (see `AcasXSafeable.scala`) -/
theorem safeable_verified (rp hp rv alo aup : ℝ) (haup : alo ≤ aup) (duration : Duration)
    (escape : EscapeSpeeds) (hBounds : Bounds rp hp rv alo) (hDuration : 0 < duration.val)
    (hEscape : escape.reverse ≤ escape.strengthen) :
    (safeableModel rp hp rv alo aup haup duration escape).Verified
      (pre := fun x => SafeableRegion rp hp rv alo aup duration escape x.command.advisory x.state)
      (post := fun x =>
        SafeableSafe rp hp rv alo aup duration escape x.command.advisory x.state) where
  safe := sorry
  timeLockFree := sorry
  nontrivial := sorry

end

end ACASX.Structured
