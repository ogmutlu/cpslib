import CPSLib.Examples.ACASX.Direct.Model
import CPSLib.Examples.ACASX.Lemmas

/-!
# Safety proofs for the ACASX advisory models, as programs

This file imports the programs and the shared lemmas (`CPSLib.Examples.ACASX.Lemmas`), not
`Challenge.lean`, and proves the five challenge statements. Each flight segment is one `@[spec]`
step whose proof transfers the corresponding scalar lemma through the `Representation`
equivalences; the loops are verified with invariants that are the safe regions themselves.
-/

noncomputable section

open CPSLib
open Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true

namespace ACASX.Direct

@[reducible]
def NoNMAC (rp hp : ℝ) (encounter : Encounter) : Prop :=
  rp < |encounter.r| ∨ hp < |encounter.h|

namespace Controller

open Representation

def lowerStep (_rp _hp rv alo a : ℝ) (encounter : Encounter) (advisory : Advisory) :=
  evolve (motionODE rv a) (domainLo alo a advisory) (encounter.r, encounter.h, encounter.v)

@[spec] theorem lowerStep_spec (rp hp rv alo a : ℝ) (encounter : Encounter)
    (advisory : Advisory) :
    ⦃0 < alo ∧ advisory.LoSafeFor encounter rp hp rv alo⦄
    lowerStep rp hp rv alo a encounter advisory
    ⦃fun (r, h, v) => advisory.LoSafeFor ⟨r, h, v⟩ rp hp rv alo⦄ := by
  constructor
  intro ⟨ha, hs⟩ result hrun
  exact (loSafeFor_iff ..).mpr
    ((Scalar.lowerStep_spec rp hp rv alo advisory.direction.sign advisory.targetv a
      encounter.r encounter.h encounter.v).le_wp
      ⟨ha, direction_valid _, (loSafeFor_iff ..).mp hs⟩ result hrun)

def delayedStep (_rp _hp rv alo _ad ε a : ℝ) (encounter : Encounter)
    (advisory : Advisory) (d : ℝ) :=
  evolve (withDelayODE rv a) (domainDelayed alo ε a advisory)
    (encounter.r, encounter.h, encounter.v, d, 0)

@[spec] theorem delayedStep_spec (rp hp rv alo ad ε a : ℝ) (encounter : Encounter)
    (advisory : Advisory) (d : ℝ) :
    ⦃0 < alo ∧ -ad ≤ advisory.direction.sign * a ∧
      advisory.DelayedSafeFor encounter rp hp rv alo ad d⦄
    delayedStep rp hp rv alo ad ε a encounter advisory d
    ⦃fun (r, h, v, d, _) => advisory.DelayedSafeFor ⟨r, h, v⟩ rp hp rv alo ad d⦄ := by
  constructor
  intro ⟨ha, hacc, hs⟩ result hrun
  exact (delayedSafeFor_iff ..).mpr
    ((Scalar.delayedStep_spec rp hp rv alo ad ε advisory.direction.sign advisory.targetv a
      encounter.r encounter.h encounter.v d).le_wp
      ⟨ha, direction_valid _, hacc, (delayedSafeFor_iff ..).mp hs⟩ result hrun)

def twoSidedStep (_rp _hp rv alo aup a : ℝ) (encounter : Encounter) (advisory : TwoSidedAdvisory) :=
  evolve (motionODE rv a) (domainTwoSided alo aup a advisory)
    (encounter.r, encounter.h, encounter.v)

@[spec] theorem twoSidedStep_spec (rp hp rv alo aup a : ℝ) (encounter : Encounter)
    (advisory : TwoSidedAdvisory) :
    ⦃0 < alo ∧ 0 < aup ∧ advisory.SafeFor encounter rp hp rv alo aup⦄
    twoSidedStep rp hp rv alo aup a encounter advisory
    ⦃fun (r, h, v) => advisory.SafeFor ⟨r, h, v⟩ rp hp rv alo aup⦄ := by
  constructor
  intro ⟨ha, haup, hs⟩ result hrun
  exact (safeFor_iff ..).mpr
    ((Scalar.twoSidedStep_spec rp hp rv alo aup advisory.direction.sign advisory.lower
      advisory.upper a encounter.r encounter.h encounter.v).le_wp
      ⟨ha, haup, direction_valid _, (safeFor_iff ..).mp hs⟩ result hrun)

theorem domainClocked_eq (alo aup : ℝ) (limit : TimeHorizon) (a : ℝ)
    (advisory : TwoSidedAdvisory) :
    domainClocked alo aup limit a advisory =
      Scalar.clockedDomain alo aup (horizonValue limit) advisory.direction.sign
        advisory.lower advisory.upper a := by
  funext ⟨r, h, v, t⟩
  apply propext
  simp only [domainClocked, Scalar.clockedDomain, includes_iff, sub_zero]
  rfl

def boundedStep (_rp _hp rv alo aup : ℝ) (limit : TimeHorizon) (a : ℝ)
    (encounter : Encounter) (advisory : TwoSidedAdvisory) (t : ℝ) :=
  evolve (motionClockedODE rv a) (domainClocked alo aup limit a advisory)
    (encounter.r, encounter.h, encounter.v, t)

@[spec] theorem boundedStep_spec (rp hp rv alo aup : ℝ) (limit : TimeHorizon) (a : ℝ)
    (encounter : Encounter) (advisory : TwoSidedAdvisory) (t : ℝ) :
    ⦃0 < alo ∧ 0 < aup ∧ advisory.SafeForWithin encounter rp hp rv alo aup limit t⦄
    boundedStep rp hp rv alo aup limit a encounter advisory t
    ⦃fun (r, h, v, t) => limit.includes 0 t ∧
      advisory.SafeForWithin ⟨r, h, v⟩ rp hp rv alo aup limit t⦄ := by
  constructor
  intro ⟨ha, haup, hs⟩ result hrun
  rw [boundedStep, domainClocked_eq] at hrun
  have h := (Scalar.boundedStep_spec rp hp rv alo aup (horizonValue limit)
    advisory.direction.sign advisory.lower advisory.upper a
    encounter.r encounter.h encounter.v t).le_wp
    ⟨ha, haup, direction_valid _, (safeForWithin_iff ..).mp hs⟩ result hrun
  exact ⟨(includes_iff ..).mpr (by simpa only [sub_zero] using h.1),
    (safeForWithin_iff ..).mpr h.2⟩

def safeableStep (_rp _hp rv alo aup : ℝ) (duration : Duration) (_vloEx _vupEx a : ℝ)
    (encounter : Encounter) (advisory : TwoSidedAdvisory) (t : ℝ) :=
  evolve (motionClockedODE rv a) (domainClocked alo aup (.bounded duration) a advisory)
    (encounter.r, encounter.h, encounter.v, t)

@[spec] theorem safeableStep_spec (rp hp rv alo aup : ℝ) (duration : Duration)
    (vloEx vupEx a : ℝ) (encounter : Encounter) (advisory : TwoSidedAdvisory) (t : ℝ) :
    ⦃0 < alo ∧ 0 < aup ∧ advisory.SafeableFor encounter rp hp rv alo aup duration t vloEx vupEx⦄
    safeableStep rp hp rv alo aup duration vloEx vupEx a encounter advisory t
    ⦃fun (r, h, v, t) => t ≤ duration.val ∧
      advisory.SafeableFor ⟨r, h, v⟩ rp hp rv alo aup duration t vloEx vupEx⦄ := by
  constructor
  intro ⟨ha, haup, hs⟩ result hrun
  rw [safeableStep, domainClocked_eq] at hrun
  have h := (Scalar.safeableStep_spec rp hp rv alo aup duration.val vloEx vupEx
    advisory.direction.sign advisory.lower advisory.upper a
    encounter.r encounter.h encounter.v t).le_wp
    ⟨ha, haup, duration.property, direction_valid _, (safeableFor_iff ..).mp hs⟩ result hrun
  exact ⟨h.1.resolve_right (not_lt.mpr duration.property), (safeableFor_iff ..).mpr h.2⟩

end Controller

namespace Controller

-- Keep VC matching from unfolding the trajectory let-bindings inside safe-region predicates.
set_option allowUnsafeReducibility true in
attribute [local irreducible] Advisory.LoSafeFor Advisory.UpSafeFor
  Advisory.DelayedSafeFor TwoSidedAdvisory.SafeFor Advisory.LoSafeForWithin
  Advisory.UpSafeForWithin TwoSidedAdvisory.SafeForWithin TwoSidedAdvisory.SafeableFor

def immediateResponseProgAnnotated
    (rp hp rv alo : ℝ) (encounter : Encounter) (advisory : Advisory) : SetM Result
    requires 0 < alo ∧ advisory.LoSafeFor encounter rp hp rv alo
    ensures res => res.advisory.LoSafeFor res.encounter rp hp rv alo
    := do
  let mut (encounter, advisory) := (encounter, advisory)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => 0 < alo ∧ advisory.LoSafeFor encounter rp hp rv alo do
    let replace ← choose Bool
    if replace then
      advisory ← choose Advisory
      ensure (advisory.LoSafeFor encounter rp hp rv alo)
    let a ← choose ℝ
    let (r, h, v) ← lowerStep rp hp rv alo a encounter advisory
    encounter := { r, h, v }
  return { encounter, advisory }

theorem immediateResponseProg_eq
    (rp hp rv alo : ℝ) (encounter : Encounter) (advisory : Advisory) :
    ACASX.Direct.immediateResponseProg rp hp rv alo encounter advisory =
      immediateResponseProgAnnotated rp hp rv alo encounter advisory := rfl

def delayedResponseProgAnnotated (rp hp rv alo ad δ ε : ℝ)
    (encounter : Encounter) (advisory : Advisory) (d : ℝ) : SetM DelayedResult
    requires 0 < alo ∧ advisory.DelayedSafeFor encounter rp hp rv alo ad d
    ensures res => res.advisory.DelayedSafeFor res.encounter rp hp rv alo ad res.d
    := do
  let mut (encounter, advisory, d) := (encounter, advisory, d)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => 0 < alo ∧ advisory.DelayedSafeFor encounter rp hp rv alo ad d do
    let replace ← choose Bool
    if replace then
      advisory ← choose Advisory
      d ← chooseFrom {δ, δ + ε}
      ensure (advisory.DelayedSafeFor encounter rp hp rv alo ad d)
    let a ← choose ℝ
    unless -ad ≤ advisory.direction.sign * a do abort
    let (r, h, v, nextDelay, _) ← delayedStep rp hp rv alo ad ε a encounter advisory d
    encounter := { r, h, v }
    d := nextDelay
  return { encounter, advisory, d }

theorem delayedResponseProg_eq (rp hp rv alo ad δ ε : ℝ)
    (encounter : Encounter) (advisory : Advisory) (d : ℝ) :
    ACASX.Direct.delayedResponseProg rp hp rv alo ad δ ε encounter advisory d =
      delayedResponseProgAnnotated rp hp rv alo ad δ ε encounter advisory d := rfl

def twoSidedResponseProgAnnotated (rp hp rv alo aup : ℝ)
    (encounter : Encounter) (advisory : TwoSidedAdvisory) : SetM TwoSidedResult
    requires 0 < alo ∧ 0 < aup ∧ advisory.SafeFor encounter rp hp rv alo aup
    ensures res => res.advisory.SafeFor res.encounter rp hp rv alo aup
    := do
  let mut (encounter, advisory) := (encounter, advisory)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => 0 < alo ∧ 0 < aup ∧ advisory.SafeFor encounter rp hp rv alo aup do
    let replace ← choose Bool
    if replace then
      advisory ← choose TwoSidedAdvisory
      ensure (advisory.SafeFor encounter rp hp rv alo aup)
    let a ← choose ℝ
    let (r, h, v) ← twoSidedStep rp hp rv alo aup a encounter advisory
    encounter := { r, h, v }
  return { encounter, advisory }

theorem twoSidedResponseProg_eq (rp hp rv alo aup : ℝ)
    (encounter : Encounter) (advisory : TwoSidedAdvisory) :
    ACASX.Direct.twoSidedResponseProg rp hp rv alo aup encounter advisory =
      twoSidedResponseProgAnnotated rp hp rv alo aup encounter advisory := rfl

end Controller

namespace Controller

@[simp] theorem horizon_includes_zero (limit : TimeHorizon) : limit.includes 0 0 := by
  cases limit with
  | unlimited => trivial
  | bounded duration => simpa [TimeHorizon.includes] using duration.property

def boundedResponseProgAnnotated (rp hp rv alo aup : ℝ) (limit : TimeHorizon)
    (encounter : Encounter) (advisory : TwoSidedAdvisory) (t : ℝ) : SetM TimedResult
    requires 0 < alo ∧ 0 < aup ∧ limit.includes 0 t ∧
      advisory.SafeForWithin encounter rp hp rv alo aup limit t
    ensures res => limit.includes 0 res.t ∧
      res.advisory.SafeForWithin res.encounter rp hp rv alo aup limit res.t
    := do
  let mut (encounter, advisory, t) := (encounter, advisory, t)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => 0 < alo ∧ 0 < aup ∧ limit.includes 0 t ∧
        advisory.SafeForWithin encounter rp hp rv alo aup limit t do
    advisory ← choose TwoSidedAdvisory
    ensure (advisory.SafeForWithin encounter rp hp rv alo aup limit 0)
    t := 0
    let m ← choose ℕ
    for _ in [:m]
        invariant _pref _suff => 0 < alo ∧ 0 < aup ∧ limit.includes 0 t ∧
          advisory.SafeForWithin encounter rp hp rv alo aup limit t do
      let a ← choose ℝ
      let (r, h, v, newTime) ← boundedStep rp hp rv alo aup limit a encounter advisory t
      encounter := { r, h, v }
      t := newTime
  return { encounter, advisory, t }
where finally
  | spec => all_goals simp_all only [horizon_includes_zero, true_and]

theorem boundedResponseProg_eq (rp hp rv alo aup : ℝ) (limit : TimeHorizon)
    (encounter : Encounter) (advisory : TwoSidedAdvisory) (t : ℝ) :
    ACASX.Direct.boundedResponseProg rp hp rv alo aup limit encounter advisory t =
      boundedResponseProgAnnotated rp hp rv alo aup limit encounter advisory t := rfl

-- Lean 4.36's verification-condition generator cannot match the `let`s that unfolding the
-- reducible `SafeableFor` exposes, so it stays folded here.
set_option allowUnsafeReducibility true in
attribute [local semireducible] TwoSidedAdvisory.SafeableFor in
def safeableResponseProgAnnotated (rp hp rv alo aup : ℝ) (duration : Duration) (vloEx vupEx : ℝ)
    (encounter : Encounter) (advisory : TwoSidedAdvisory) (t : ℝ) : SetM TimedResult
    requires 0 < alo ∧ 0 < aup ∧ t ≤ duration.val ∧
      advisory.SafeableFor encounter rp hp rv alo aup duration t vloEx vupEx
    ensures res => res.t ≤ duration.val ∧
      res.advisory.SafeableFor res.encounter rp hp rv alo aup duration res.t vloEx vupEx
    := do
  let mut (encounter, advisory, t) := (encounter, advisory, t)
  let n ← choose ℕ
  for _ in [:n]
      invariant _pref _suff => 0 < alo ∧ 0 < aup ∧ t ≤ duration.val ∧
        advisory.SafeableFor encounter rp hp rv alo aup duration t vloEx vupEx do
    advisory ← choose TwoSidedAdvisory
    ensure (advisory.SafeableFor encounter rp hp rv alo aup duration 0 vloEx vupEx)
    t := 0
    let m ← choose ℕ
    for _ in [:m]
        invariant _pref _suff => 0 < alo ∧ 0 < aup ∧ t ≤ duration.val ∧
          advisory.SafeableFor encounter rp hp rv alo aup duration t vloEx vupEx do
      let a ← choose ℝ
      let (r, h, v, newTime) ← safeableStep rp hp rv alo aup duration vloEx vupEx a
        encounter advisory t
      encounter := { r, h, v }
      t := newTime
  return { encounter, advisory, t }

theorem safeableResponseProg_eq (rp hp rv alo aup : ℝ) (duration : Duration) (vloEx vupEx : ℝ)
    (encounter : Encounter) (advisory : TwoSidedAdvisory) (t : ℝ) :
    ACASX.Direct.safeableResponseProg rp hp rv alo aup duration vloEx vupEx encounter advisory t =
      safeableResponseProgAnnotated rp hp rv alo aup duration vloEx vupEx
        encounter advisory t := rfl

end Controller

open Representation Controller

/--
Immediate response avoids a near mid-air collision and preserves the lower safe
region, assuming the initial encounter is safe and the parameter bounds hold.
See Theorem 1.
-/
theorem immediate_safe :
    ∀ (rp hp rv alo : ℝ) (encounter : Encounter) (advisory : Advisory),
      Bounds rp hp rv alo →
        advisory.LoSafeFor encounter rp hp rv alo →
          ∀ res ∈ SetM.run (immediateResponseProg rp hp rv alo encounter advisory),
            NoNMAC rp hp res.encounter ∧
            res.advisory.LoSafeFor res.encounter rp hp rv alo  := by
  intro rp hp rv alo encounter advisory hb hs res hrun
  rw [immediateResponseProg_eq] at hrun
  have hs' := (immediateResponseProgAnnotated.spec rp hp rv alo encounter advisory).le_wp
    ⟨hb.2.2.2, hs⟩ res hrun
  exact ⟨Scalar.lower_implies_noNMAC rp hp rv alo _ _ _ _ _
    hb.2.2.2 (direction_valid _) ((loSafeFor_iff ..).mp hs'), hs'⟩

/--
Delayed response avoids a near mid-air collision and preserves the delayed safe
region for the returned encounter, advisory, and remaining delay, under the stated bounds.
See Theorem 2.
-/
theorem delayed_safe :
    ∀ (rp hp rv alo ad δ ε : ℝ) (encounter : Encounter) (advisory : Advisory) (d : ℝ),
      Bounds rp hp rv alo → (0 ≤ ad ∧ 0 ≤ δ ∧ 0 ≤ ε) →
        advisory.DelayedSafeFor encounter rp hp rv alo ad d →
          ∀ res ∈ SetM.run (delayedResponseProg rp hp rv alo ad δ ε encounter advisory d),
            NoNMAC rp hp res.encounter ∧
            res.advisory.DelayedSafeFor res.encounter rp hp rv alo ad res.d  := by
  intro rp hp rv alo ad δ ε encounter advisory d hb _ hs res hrun
  rw [delayedResponseProg_eq] at hrun
  have hs' := (delayedResponseProgAnnotated.spec rp hp rv alo ad δ ε encounter advisory d).le_wp
    ⟨hb.2.2.2, hs⟩ res hrun
  exact ⟨Scalar.delayed_noNMAC rp hp rv alo ad _ _ _ _ _ _
    hb.2.2.2 (direction_valid _) ((delayedSafeFor_iff ..).mp hs'), hs'⟩

/--
Two-sided response avoids a near mid-air collision from a safe initial encounter,
assuming the parameter bounds and `alo ≤ aup`. See Theorem 3.
-/
theorem two_sided_safe :
    ∀ (rp hp rv alo aup : ℝ) (encounter : Encounter) (advisory : TwoSidedAdvisory),
      Bounds rp hp rv alo → alo ≤ aup →
        advisory.SafeFor encounter rp hp rv alo aup →
          ∀ res ∈ SetM.run (twoSidedResponseProg rp hp rv alo aup encounter advisory),
            NoNMAC rp hp res.encounter  := by
  intro rp hp rv alo aup encounter advisory hb haup hs res hrun
  have ha := hb.2.2.2
  rw [twoSidedResponseProg_eq] at hrun
  have hs' := (twoSidedResponseProgAnnotated.spec rp hp rv alo aup encounter advisory).le_wp
    ⟨ha, ha.trans_le haup, hs⟩ res hrun
  rcases (safeFor_iff ..).mp hs' with hlo | hup
  · exact Scalar.lower_implies_noNMAC rp hp rv alo _ _ _ _ _ ha (direction_valid _) hlo
  · exact Scalar.upper_implies_noNMAC rp hp rv aup _ _ _ _ _
      (ha.trans_le haup) (direction_valid _) hup

/--
Bounded-time response avoids a near mid-air collision and preserves safety for the
remaining horizon, assuming an initially safe encounter within the horizon. See Theorem 4.
-/
theorem bounded_safe :
    ∀ (rp hp rv alo aup : ℝ) (limit : TimeHorizon) (encounter : Encounter)
      (advisory : TwoSidedAdvisory) (t : ℝ),
      Bounds rp hp rv alo ∧ 0 < aup → limit.includes 0 t →
        advisory.SafeForWithin encounter rp hp rv alo aup limit t →
          ∀ res ∈ SetM.run (boundedResponseProg rp hp rv alo aup limit encounter advisory t),
            NoNMAC rp hp res.encounter ∧ limit.includes 0 res.t ∧
            res.advisory.SafeForWithin res.encounter rp hp rv alo aup limit res.t  := by
  intro rp hp rv alo aup limit encounter advisory t hb ht hs res hrun
  rw [boundedResponseProg_eq] at hrun
  have hs' := (boundedResponseProgAnnotated.spec rp hp rv alo aup limit encounter advisory t).le_wp
    ⟨hb.1.2.2.2, hb.2, ht, hs⟩ res hrun
  refine ⟨?_, hs'⟩
  exact Scalar.bounded_region_noNMAC rp hp rv alo aup (horizonValue limit) res.t
    _ _ _ _ _ _ hb.1.2.2.2 hb.2 (direction_valid _)
    (by simpa only [sub_zero] using (includes_iff ..).mp hs'.1)
    ((safeForWithin_iff ..).mp hs'.2)

/--
Safeable response avoids a near mid-air collision and preserves the clock bound
and availability of an unlimited-time safe follow-up, under the stated assumptions.
See Theorem 5.
-/
theorem safeable_safe :
    ∀ (rp hp rv alo aup : ℝ) (duration : Duration) (vloEx vupEx : ℝ)
      (encounter : Encounter) (advisory : TwoSidedAdvisory) (t : ℝ),
      Bounds rp hp rv alo → alo ≤ aup → t ≤ duration.val →
        advisory.SafeableFor encounter rp hp rv alo aup duration t vloEx vupEx →
          ∀ res ∈ SetM.run (safeableResponseProg
              rp hp rv alo aup duration vloEx vupEx encounter advisory t),
            NoNMAC rp hp res.encounter ∧ res.t ≤ duration.val ∧
            res.advisory.SafeableFor
              res.encounter rp hp rv alo aup duration res.t vloEx vupEx  := by
  intro rp hp rv alo aup duration vloEx vupEx encounter advisory t hb haup ht hs res hrun
  have ha := hb.2.2.2
  rw [safeableResponseProg_eq] at hrun
  have hs' := (safeableResponseProgAnnotated.spec rp hp rv alo aup duration vloEx vupEx
    encounter advisory t).le_wp ⟨ha, ha.trans_le haup, ht, hs⟩ res hrun
  refine ⟨?_, hs'⟩
  exact Scalar.safeable_region_noNMAC rp hp rv alo aup duration.val res.t vloEx vupEx
    _ _ _ _ _ _ ha (ha.trans_le haup) (direction_valid _) (Or.inl hs'.1)
    ((safeableFor_iff ..).mp hs'.2)

end ACASX.Direct
