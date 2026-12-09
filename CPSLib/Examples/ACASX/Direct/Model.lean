import CPSLib.Examples.ACASX.Defs

/-!
# ACASX (STTT17): the paper's models as programs

The paper's five advisory models, transcribed directly: each is one hybrid program that repeats
an advisory choice followed by the flight of the encounter. The advisories, the encounter, the
safe regions and the response conditions are those of `CPSLib.Examples.ACASX.Defs`; this file
adds the evolutions and the loops. The problem and the idea of each model are explained in
`Structured/Model.lean`.
-/

open CPSLib

namespace ACASX.Direct

noncomputable section

/-!
## Model 1: Immediate Response (see Section 3)

The idea of this model is explained in `Structured/Model.lean`.
-/

/--
The ODE describing the change of the `Encounter` state `(r, h, v)` during flight.
`r' = -rv`, `h' = -v`, `v' = a`. (see Eq. (1))
-/
def motionODE (rv a : ℝ) : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)
  | (_r, _h, v) => (-rv, -v, a)

/--
The evolution requires this condition throughout the flight segment, so the pilot
must immediately respond and comply with the advisory. (see Eq. (1))
-/
def domainLo (alo a : ℝ) (advisory : Advisory) : ℝ × ℝ × ℝ → Prop
  | (_r, _h, v) => advisory.IsSatisfiedLo v a alo

/--
The result of an immediate-response run.
- `encounter`: the final encounter state.
- `advisory`: the advisory in effect at that state.
-/
structure Result where
  encounter : Encounter
  advisory : Advisory

/--
Program for advisory selection and flight with immediate pilot response.
Each iteration keeps the current advisory or selects one that passes `LoSafeFor`,
then follows `motionODE` for any duration permitted by `domainLo`.

Returns all possible final encounters and advisories after any finite number of
iterations, including zero. Advisory choices that fail the safety test are rejected.
(see Eq. 1 and `acasx.kyx`)

See `ACASX.Direct.immediate_safe` in `CPSLib.Examples.ACASX.Direct.Challenge` for its safety claim.
-/
def immediateResponseProg
    (rp hp rv alo : ℝ) (encounter : Encounter) (advisory : Advisory) : SetM Result := do
  let mut (encounter, advisory) := (encounter, advisory)
  let n ← choose ℕ
  for _ in [:n] do
    let replace ← choose Bool
    if replace then
      advisory ← choose Advisory
      ensure (advisory.LoSafeFor encounter rp hp rv alo)
    let a ← choose ℝ
    let (r, h, v) ← evolve (motionODE rv a) (domainLo alo a advisory)
                           (encounter.r, encounter.h, encounter.v)
    encounter := { r, h, v }
  return { encounter, advisory }

/-!
## Model 2: Delayed Response (see Section 4)

The idea of this model is explained in `Structured/Model.lean`.
-/

/--
The ODE describing the encounter, remaining response delay, and segment clock
`(r, h, v, d, t)` during flight. `r' = -rv`, `h' = -v`, `v' = a`, `d' = -1`,
`t' = 1`. The delay counts down while the clock counts up. (see Eq. (4))
-/
def withDelayODE (rv a : ℝ) : (ℝ × ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ × ℝ)
  | (_r, _h, v, _d, _t) => (-rv, -v, a, -1, 1)

/--
The evolution requires this condition throughout the flight segment. The segment
clock must stay at most `ε`. Once `d ≤ 0`, the pilot must comply with advisory;
before then, compliance is not required. (see Eq. (4))
-/
def domainDelayed (alo ε a : ℝ) (advisory : Advisory) :
    ℝ × ℝ × ℝ × ℝ × ℝ → Prop
  | (_r, _h, v, d, t) => t ≤ ε ∧ (d ≤ 0 → advisory.IsSatisfiedLo v a alo)

structure DelayedResult extends Result where
  d : ℝ

/--
Program for advisory selection and flight with delayed pilot response.
Each iteration keeps the current advisory or selects one that passes `DelayedSafeFor`.

The input `d` is the remaining response delay for the advisory already in effect
at the start of the run. Keeping that advisory preserves its current countdown.
During flight, `d` decreases at rate one. A nonpositive `d` means the pilot must
already comply with the advisory.

A new advisory chooses remaining delay `δ` or `δ + ε`. The first is the ordinary
advisory case, the second represents COC backed by an advisory that can safely be
issued after the system delay `ε` and followed after the pilot delay `δ`.
(see Eq. (4), and `safe_delay_implicit.kyx`)

See `ACASX.Direct.delayed_safe` in `CPSLib.Examples.ACASX.Direct.Challenge` for its safety claim.
-/
def delayedResponseProg (rp hp rv alo ad δ ε : ℝ)
    (encounter : Encounter) (advisory : Advisory) (d : ℝ) : SetM DelayedResult := do
  let mut (encounter, advisory, d) := (encounter, advisory, d)
  let n ← choose ℕ
  for _ in [:n] do
    let replace ← choose Bool
    if replace then
      advisory ← choose Advisory
      d ← chooseFrom {δ, δ + ε}
      ensure (advisory.DelayedSafeFor encounter rp hp rv alo ad d)
    let a ← choose ℝ
    unless -ad ≤ advisory.direction.sign * a do abort
    let (r, h, v, nextDelay, _) ← evolve (withDelayODE rv a)
                                         (domainDelayed alo ε a advisory)
                                         (encounter.r, encounter.h, encounter.v, d, 0)
    encounter := { r, h, v }
    d := nextDelay
  return { encounter, advisory, d }

/-!
## Model 3: Two-Sided Advisories (see Section 5.1)

The idea of this model is explained in `Structured/Model.lean`.
-/

/--
The evolution requires both response conditions throughout the flight segment.
The lower prevents accelarating too slowly, while the upper limits motion
in the advisory's direction. (see Eq. (5))
-/
def domainTwoSided (alo aup a : ℝ) (advisory : TwoSidedAdvisory) : ℝ × ℝ × ℝ → Prop
  | (_r, _h, v) => advisory.lowerAdvisory.IsSatisfiedLo v a alo ∧
                     advisory.upperAdvisory.IsSatisfiedUp v a aup

/--
The result of a two-sided-response run.
- `encounter`: the final encounter state.
- `advisory`: the advisory in effect at that state.
-/
structure TwoSidedResult where
  encounter : Encounter
  advisory : TwoSidedAdvisory

/--
Program for advisory selection and flight with two-sided response constraints.
Each iteration keeps the current advisory or selects one that passes `SafeFor`,
then follows `motionODE` for any duration permitted by `domainTwoSided`.

Returns all possible final encounters and two-sided advisories after any finite
number of iterations, including zero. A selected advisory must be safe even if
followed forever. (see Eq. (5), Theorem 3, and `acasxtwosided.kyx`)

See `ACASX.Direct.two_sided_safe` in `CPSLib.Examples.ACASX.Direct.Challenge` for its safety claim.
-/
def twoSidedResponseProg (rp hp rv alo aup : ℝ)
    (encounter : Encounter) (advisory : TwoSidedAdvisory) : SetM TwoSidedResult := do
  let mut (encounter, advisory) := (encounter, advisory)
  let n ← choose ℕ
  for _ in [:n] do
    let replace ← choose Bool
    if replace then
      advisory ← choose TwoSidedAdvisory
      ensure (advisory.SafeFor encounter rp hp rv alo aup)
    let a ← choose ℝ
    let (r, h, v) ← evolve (motionODE rv a) (domainTwoSided alo aup a advisory)
                           (encounter.r, encounter.h, encounter.v)
    encounter := { r, h, v }
  return { encounter, advisory }

/-!
## Model 4: Bounded-Time Safety (see Section 5.2)

Models 4 and 5 share one program with a clock; they differ in the test a new advisory must pass.
The idea of this model is explained in `Structured/Model.lean`.
-/


/--
The ODE describing the encounter and advisory clock `(r, h, v, t)` during flight.
`r' = -rv`, `h' = -v`, `v' = a`, `t' = 1`. The clock measures time spent following
the current advisory. (see Eq. (8))
-/
def motionClockedODE (rv a : ℝ) : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ)
  | (_r, _h, v, _t) => (-rv, -v, a, 1)

/--
The evolution requires the advisory's clock to stay within `limit` and both
advisories are followed throughout the flight segment. (see Eq. (8))
-/
def domainClocked (alo aup : ℝ) (limit : TimeHorizon) (a : ℝ)
    (advisory : TwoSidedAdvisory) : ℝ × ℝ × ℝ × ℝ → Prop
  | (_r, _h, v, t) => limit.includes 0 t ∧
    advisory.lowerAdvisory.IsSatisfiedLo v a alo ∧
    advisory.upperAdvisory.IsSatisfiedUp v a aup

/--
The result of a clocked run, extending `TwoSidedResult` with the advisory's clock.
- `t`: elapsed time since the most recent advisory selection and clock reset,
  or the supplied initial clock advanced by flight if no reset occurred.
-/
structure TimedResult extends TwoSidedResult where
  t : ℝ

/--
The shared program for bounded-time safety and safeability.
Each outer iteration selects a new two-sided advisory, checks `Safe` at clock zero,
and resets the clock. Inner iterations choose acceleration and follow `motionClockedODE`
for any duration permitted by `domainClocked`, without resetting the clock.

Returns all possible final encounters, advisories, and clocks after any finite number
of outer and inner iterations, including zero. (see Eqs. (8) and (9))
-/
def clockedResponseProg (rv alo aup : ℝ) (limit : TimeHorizon)
    (Safe : Encounter → TwoSidedAdvisory → ℝ → Prop) (encounter : Encounter)
    (advisory : TwoSidedAdvisory) (t : ℝ) : SetM TimedResult := do
  let mut (encounter, advisory, t) := (encounter, advisory, t)
  let n ← choose ℕ
  for _ in [:n] do
    advisory ← choose TwoSidedAdvisory
    ensure (Safe encounter advisory 0)
    t := 0
    let m ← choose ℕ
    for _ in [:m] do
      let a ← choose ℝ
      let (r, h, v, newTime) ← evolve (motionClockedODE rv a)
                                      (domainClocked alo aup limit a advisory)
                                      (encounter.r, encounter.h, encounter.v, t)
      encounter := { r, h, v }
      t := newTime
  return { encounter, advisory, t }

/--
Program for advisory selection and flight with bounded-time safety.
Uses `clockedResponseProg` with `SafeForWithin` as the advisory-acceptance condition.
A finite horizon limits each advisory's flight time; it does not guarantee that a
safe next advisory can be selected when that horizon ends. (see Eq. (8))

See `ACASX.Direct.bounded_safe` in `CPSLib.Examples.ACASX.Direct.Challenge` for its safety claim.
-/
def boundedResponseProg (rp hp rv alo aup : ℝ) (limit : TimeHorizon)
    (encounter : Encounter) (advisory : TwoSidedAdvisory) (t : ℝ) : SetM TimedResult :=
  clockedResponseProg
    rv alo aup limit
    (fun encounter advisory t =>
      advisory.SafeForWithin encounter rp hp rv alo aup limit t)
    encounter advisory t

/-!
## Model 5: Safeability (see Section 5.3)

The idea of this model is explained in `Structured/Model.lean`.
-/

/--
Program for advisory selection and flight with safe follow-up conditions.
Uses `clockedResponseProg` with `SafeableFor` as the advisory-acceptance condition.
The condition checks continuation beyond the current finite horizon; the program
does not execute that follow-up as a separate phase or assert that every advisory
choice succeeds. (see Eq. (9), Theorem 5, and `AcasXSafeable.scala`)

See `ACASX.Direct.safeable_safe` in `CPSLib.Examples.ACASX.Direct.Challenge` for its safety claim.
-/
def safeableResponseProg (rp hp rv alo aup : ℝ) (duration : Duration) (vloEx vupEx : ℝ)
    (encounter : Encounter) (advisory : TwoSidedAdvisory) (t : ℝ) : SetM TimedResult :=
  clockedResponseProg
    rv alo aup (.bounded duration)
    (fun encounter advisory t =>
      advisory.SafeableFor encounter rp hp rv alo aup duration t vloEx vupEx)
    encounter advisory t

end

end ACASX.Direct
