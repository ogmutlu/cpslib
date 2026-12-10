import CPSLib.Core.ODE
import CPSLib.Tactic.DeriveState

/-!
# ACASX Case Study (STTT17): shared definitions

The definitions both formulations of the case study use: the advisories, the encounter, the
safe regions in their implicit form, the response conditions of the pilot, and the assumptions on
the constants. They are listed here for reference. The ideas behind them are explained in
`Structured/Model.lean`, which introduces each where its model uses it.

The advisory models are modelled twice:
- `Direct/`: the paper's Models 1 to 5, transcribed directly as programs.
- `Structured/`: the same five models as triggered models of `CPSLib.Stdlib.Models`.
-/

noncomputable section

open CPSLib

namespace ACASX

/--
Displacement after time `t`, starting at velocity `v` with constant acceleration `a`.
-/
noncomputable def displacement (a v t : ℝ) : ℝ := (a / 2) * t ^ 2 + v * t

/--
The direction of an ACAS X advisory: up or down.
Its sign is used in arithmetic expressions.
-/
inductive Direction where
  | up
  | down
deriving DecidableEq, Repr

def Direction.sign : Direction → ℝ
  | .up => 1
  | .down => -1

/--
An advisory given by ACAS X, specifying a direction and a target vertical velocity.
- `direction`: upward or downward advisory direction.
- `targetv`: target vertical velocity for ownship (positive for up, negative for down).
-/
structure Advisory where
  direction : Direction
  targetv : ℝ

/--
The shortfall of `v` relative to the advisory's `targetv`, in advisory's direction.
For example, given a downward advisory with target `-5`, `v=2` has shortfall `7`.
Zero if the target is already met or exceeded in that direction.
-/
@[reducible]
def Advisory.shortfallOf (advisory : Advisory) (v : ℝ) : ℝ :=
  max 0 (advisory.direction.sign * (advisory.targetv - v))

/--
The encounter state of the ownship and intruder.
- `r`: signed horizontal separation, intruder position minus ownship position.
- `h`: signed altitude difference, intruder minus ownship.
- `v`: ownship's signed vertical velocity.
-/
structure Encounter where
  r : ℝ
  h : ℝ
  v : ℝ
  deriving ODEState

/--
Holds when, after time `t` (starting from an initial `encounter` state), the intruder is
horizontally farther than `rp` from the ownship position, or vertically separated from
it by more than `hp` on the side *opposite* the advisory's direction. Here `rv` is the
constant horizontal closing speed and `hn` is the ownship's vertical displacement.
-/
def AircraftSeparatedLo
    (advisory : Advisory) (encounter : Encounter) (rp hp rv t hn : ℝ) : Prop :=
  rp < |encounter.r - rv * t| ∨ advisory.direction.sign * (encounter.h - hn) < -hp

/--
Same as `AircraftSeparatedLo`, but in the second disjunct, require the intruder to be
vertically separated from the ownship by more than `hp` on the *same* side of the
advisory's direction.
-/
def AircraftSeparatedUp
    (advisory : Advisory) (encounter : Encounter) (rp hp rv t hn : ℝ) : Prop :=
  rp < |encounter.r - rv * t| ∨ hp < advisory.direction.sign * (encounter.h - hn)

/-!
## Model 1: Immediate Response
-/

/--
Guarantees that `hn` is a *lower* bound on the vertical displacement of the ownship in
advisory's direction.

More precisely, assuming `v` initially does not exceed the target in advisory's direction,
this predicate holds when `hn` is the ownship's signed vertical displacement after time
`t` along the reference trajectory: start with vertical velocity `v`, accelerate in the
advisory's direction with magnitude `alo` until reaching the advisory's target velocity,
then keep that velocity. If `v` already meets or exceeds the target velocity `vlo` in
advisory’s direction, ownship uses `vlo` throughout. So, `hn` is a strict lower bound
in that case. (see Fig. 3, `A`)
-/
@[reducible]
def Advisory.DisplacementLo (advisory : Advisory) (alo v t : ℝ) (hn : ℝ) : Prop :=
  let w := advisory.direction.sign
  let vlo := advisory.targetv
  let timeToTarget := (advisory.shortfallOf v) / alo
  -- Before reaching the target: accelerate with `w * alo`.
  (0 ≤ t ∧ t < timeToTarget ∧ hn = displacement (a := w * alo) v t) ∨
  -- Afterward: keep the target velocity `vlo`.
  (timeToTarget ≤ t ∧ hn = (vlo * t) - w * (advisory.shortfallOf v) ^ 2 / (2 * alo))

/--
Holds when the encounter lies in the lower safe region of the advisory. That means, the
advisory is safe to follow for unlimited time, assuming a lower bound on the displacement
of ownship in advisory's direction. (see Fig. 3, `L⁻¹_impl`)
-/
@[reducible]
def Advisory.LoSafeFor
    (advisory : Advisory) (encounter : Encounter) (rp hp rv alo : ℝ) : Prop :=
  ∀ t hn, advisory.DisplacementLo alo encounter.v t hn →
    AircraftSeparatedLo advisory encounter rp hp rv t hn

/--
The pilot must accelerate in the advisory's direction at a rate of at least `alo`
until the target velocity is reached. At or beyond the target, this condition
places no restriction on acceleration. (see Eq. (1))
-/
@[reducible]
def Advisory.IsSatisfiedLo (advisory : Advisory) (v a alo : ℝ) : Prop :=
  let w := advisory.direction.sign
  (w * advisory.targetv ≤ w * v) ∨ (alo ≤ w * a)

/-!
## Model 2: Delayed Response
-/

/--
Holds when an `advisory` is safe for a given `encounter` state and
remaining response delay `d`, which can become negative after response starts.

The ownship first accelerates opposite to the advisory's direction with magnitude
`ad` for `max 0 d` time units. It then follows `DisplacementLo` from the height `hd`
and velocity `vd` reached during the delay. At every time, `AircraftSeparatedLo` must
hold. (see Fig. 5, `Dᵈ_impl` and `safe_delay_implicit.kyx`)
-/
@[reducible]
def Advisory.DelayedSafeFor
    (advisory : Advisory) (encounter : Encounter) (rp hp rv alo ad d : ℝ) : Prop :=
  let w := advisory.direction.sign
  ∀ t hn hd vd,
    let duringDelay := 0 ≤ t ∧ t < max 0 d ∧
                         hn = displacement (a := -w * ad) encounter.v t
    let afterDelay := (hd = displacement (a := -w * ad) encounter.v (max 0 d) ∧
                        vd - encounter.v = -w * ad * max 0 d) ∧
                        advisory.DisplacementLo alo vd (t - max 0 d) (hn - hd)
    duringDelay ∨ afterDelay → AircraftSeparatedLo advisory encounter rp hp rv t hn

/-!
## Model 3: Two-Sided Advisories
-/

/--
A two-sided advisory
- `direction`: the direction shared by the lower and upper advisory views.
- `lower`: lower target velocity in the advisory's direction.
- `upper`: upper target velocity in the advisory's direction.
-/
structure TwoSidedAdvisory where
  direction : Direction
  lower : ℝ
  upper : ℝ

def TwoSidedAdvisory.lowerAdvisory (advisory : TwoSidedAdvisory) : Advisory :=
  { direction := advisory.direction, targetv := advisory.lower }

def TwoSidedAdvisory.upperAdvisory (advisory : TwoSidedAdvisory) : Advisory :=
  { direction := advisory.direction, targetv := advisory.upper }

/--
Counterpart of `DisplacementLo`. Guarantees that `hn` is an *upper* bound on the vertical
displacement of the ownship in advisory's direction. (see Fig. 8, `Aup`)
-/
@[reducible]
def Advisory.DisplacementUp (advisory : Advisory) (aup v t hn : ℝ) : Prop :=
  let w := advisory.direction.sign
  let vup := advisory.targetv
  let timeToTarget := advisory.shortfallOf v / aup
  -- Before reaching the target: accelerate with `w * aup`
  (0 ≤ t ∧ t < timeToTarget ∧ hn = displacement (a := w * aup) v t) ∨
  -- Afterward: keep the target velocity or the initial velocity if it already exceeds it
  (timeToTarget ≤ t ∧
    hn = w * (max (w * vup) (w * v)) * t - w * advisory.shortfallOf v ^ 2 / (2 * aup))

/--
Counterpart of `LoSafeFor`: the encounter lies in the upper safe region
of the advisory. That means, the advisory is safe to follow for unlimited time, assuming
an upper bound on the displacement of ownship in advisory's direction.
(see Fig. 8, `U⁻¹_impl`)
-/
@[reducible]
def Advisory.UpSafeFor
    (advisory : Advisory) (encounter : Encounter) (rp hp rv aup : ℝ) : Prop :=
  ∀ t hn, advisory.DisplacementUp aup encounter.v t hn →
    AircraftSeparatedUp advisory encounter rp hp rv t hn

/--
Holds when the encounter lies in the lower safe region of the lower advisory or
the upper safe region of the upper advisory. Either condition guarantees safety
for an unlimited time under the corresponding response condition.
(see Fig. 8, `C⁻¹_impl`)
-/
@[reducible]
def TwoSidedAdvisory.SafeFor
    (advisory : TwoSidedAdvisory) (encounter : Encounter) (rp hp rv alo aup : ℝ) : Prop :=
  advisory.lowerAdvisory.LoSafeFor encounter rp hp rv alo  ∨
    advisory.upperAdvisory.UpSafeFor encounter rp hp rv aup

/--
The pilot may accelerate in the advisory's direction at a rate of at most `aup`
while the target velocity has not been exceeded. Beyond the target, the pilot
must stop accelerating in that direction. (see Eq. (5))
-/
@[reducible]
def Advisory.IsSatisfiedUp (advisory : Advisory) (v a aup : ℝ) : Prop :=
  let w := advisory.direction.sign
  (w * v ≤ w * advisory.targetv ∧ w * a ≤ aup) ∨ w * a ≤ 0

/-!
## Model 4: Bounded-Time Safety
-/

abbrev Duration := { duration : ℝ // 0 ≤ duration }

/--
The advisory's time horizon: unlimited or bounded by a nonnegative duration.
-/
inductive TimeHorizon where
  | unlimited
  | bounded (duration : Duration)

/--
Holds when future time `tn` is within the horizon remaining at clock `t`.
-/
def TimeHorizon.includes : TimeHorizon → ℝ → ℝ → Prop
  | .unlimited, _, _ => True
  | .bounded duration, t, tn => tn ≤ duration.val - t

/--
Holds when the encounter lies in the lower safe region of the advisory for the remaining
horizon.
-/
@[reducible]
def Advisory.LoSafeForWithin (advisory : Advisory) (encounter : Encounter)
    (rp hp rv alo : ℝ) (limit : TimeHorizon) (t : ℝ) : Prop :=
  ∀ tn hn,
    limit.includes t tn ∧ advisory.DisplacementLo alo encounter.v tn hn →
      AircraftSeparatedLo advisory encounter rp hp rv tn hn

/--
Holds when the encounter lies in the upper safe region of the advisory for the remaining
horizon.
-/
@[reducible]
def Advisory.UpSafeForWithin (advisory : Advisory) (encounter : Encounter)
    (rp hp rv aup : ℝ) (limit : TimeHorizon) (t : ℝ) : Prop :=
  ∀ tn hn,
    limit.includes t tn ∧ advisory.DisplacementUp aup encounter.v tn hn →
      AircraftSeparatedUp advisory encounter rp hp rv tn hn

/--
Holds when the encounter lies in the lower or upper safe region for the remaining
horizon. For a finite horizon, this condition gives no guarantee beyond its endpoint.
(see Fig. 10, `Cε_impl` and `bounded_implicit.kyx`)
-/
@[reducible]
def TwoSidedAdvisory.SafeForWithin (advisory : TwoSidedAdvisory) (encounter : Encounter)
    (rp hp rv alo aup : ℝ) (limit : TimeHorizon) (t : ℝ) : Prop :=
  advisory.lowerAdvisory.LoSafeForWithin encounter rp hp rv alo limit t ∨
    advisory.upperAdvisory.UpSafeForWithin encounter rp hp rv aup limit t

/-!
## Model 5: Safeability
-/

/--
Extends `DisplacementLo` with velocity `vn`. Guarantees `hn` and `vn` are lower bounds
on vertical displacement and endpoint velocity in advisory's direction. (see Fig. 12)
-/
@[reducible]
def Advisory.EndpointLo (advisory : Advisory) (alo v τ hn vn : ℝ) : Prop :=
  let w := advisory.direction.sign
  let timeToTarget := advisory.shortfallOf v / alo
  advisory.DisplacementLo alo v τ hn ∧
    ((0 ≤ τ ∧ τ < timeToTarget ∧ vn = w * alo * τ + v) ∨
      (timeToTarget ≤ τ ∧ vn = advisory.targetv))

/--
Extends `DisplacementUp` with velocity `vn`. Guarantees `hn` and `vn` are upper bounds
on vertical displacement and endpoint velocity in advisory's direction. (see Fig. 12)
-/
@[reducible]
def Advisory.EndpointUp (advisory : Advisory) (aup v τ hn vn : ℝ) : Prop :=
  let w := advisory.direction.sign
  let vup := advisory.targetv
  let timeToTarget := advisory.shortfallOf v / aup
  advisory.DisplacementUp aup v τ hn ∧
    ((0 ≤ τ ∧ τ < timeToTarget ∧ vn = w * aup * τ + v) ∨
      (timeToTarget ≤ τ ∧ vn = w * max (w * vup) (w * v)))

/--
Holds when the advisory is safe for the remaining finite horizon and admits a safe
follow-up from the corresponding reference endpoint. The lower branch checks a
follow-up in the same direction with target `vloEx`. The upper branch checks a
reversed direction with target `vupEx`. Both follow-ups use the unbounded `LoSafeFor`.
(see Fig. 12, `Csafeable(ε)_impl`)

- `duration`: total finite advisory horizon.
- `t`: current clock; the endpoint is `duration - t` time units away. (`ε` in paper)
- `rv`: constant horizontal closing speed.
- `alo`, `aup`: acceleration magnitudes for the lower and upper reference trajectories.
-/
@[reducible]
def TwoSidedAdvisory.SafeableFor (advisory : TwoSidedAdvisory) (encounter : Encounter)
    (rp hp rv alo aup : ℝ) (duration : Duration) (t vloEx vupEx : ℝ) : Prop :=
  let τ := duration.val - t
  (advisory.lowerAdvisory.LoSafeForWithin encounter rp hp rv alo (.bounded duration) t ∧
    ∀ hn vn,
      advisory.lowerAdvisory.EndpointLo alo encounter.v τ hn vn →
        let nextAdv : Advisory := { direction := advisory.direction, targetv := vloEx }
        let newEnc := { r := encounter.r - rv * τ, h := encounter.h - hn, v := vn }
        nextAdv.LoSafeFor newEnc rp hp rv alo) ∨
  (advisory.upperAdvisory.UpSafeForWithin encounter rp hp rv aup (.bounded duration) t ∧
    ∀ hn vn,
      advisory.upperAdvisory.EndpointUp aup encounter.v τ hn vn →
        let reverse := if advisory.direction = .down then .up else .down
        let nextAdv : Advisory := { direction := reverse, targetv := vupEx }
        let newEnc := { r := encounter.r - rv * τ, h := encounter.h - hn, v := vn }
        nextAdv.LoSafeFor newEnc rp hp rv alo)

/--
The vertical speeds of the escapes, relative to the displayed advisory's direction.
- `strengthen`: a strengthening flies at `strengthen` in the advisory's direction.
- `reverse`: a reversal flies at `reverse` in the opposite direction.

For example, with `strengthen = 2500` and `reverse = 1500` (ft/min), the escapes of a climb are
"climb at least 2500" and "descend at least 1500", and those of a descent are "descend at least
2500" and "climb at least 1500".
-/
structure EscapeSpeeds where
  strengthen : ℝ
  reverse : ℝ

/-- The target of the strengthening of an advisory in `direction`. -/
def EscapeSpeeds.strengthenTarget (escape : EscapeSpeeds) (direction : Direction) : ℝ :=
  direction.sign * escape.strengthen

/-- The target of the reversal of an advisory in `direction`: it points the other way. -/
def EscapeSpeeds.reverseTarget (escape : EscapeSpeeds) (direction : Direction) : ℝ :=
  -direction.sign * escape.reverse

/--
`SafeableFor` with escapes relative to the advisory's direction: the strengthening targets
`escape.strengthenTarget` and the reversal `escape.reverseTarget` of the advisory's direction.
The KYX artifact fixes both targets as vertical speeds shared by both directions (`vloEx`, `vupEx`).
-/
@[reducible]
def TwoSidedAdvisory.SafeableWith (advisory : TwoSidedAdvisory) (encounter : Encounter)
    (rp hp rv alo aup : ℝ) (duration : Duration) (t : ℝ) (escape : EscapeSpeeds) : Prop :=
  advisory.SafeableFor encounter rp hp rv alo aup duration t
    (escape.strengthenTarget advisory.direction) (escape.reverseTarget advisory.direction)

/-!
## Assumptions on the constants
-/

/--
The protected zone around the ownship has a nonnegative radius `rp` and a positive half
height `hp`, the intruder closes in at a nonnegative speed `rv`, and a pilot who follows an
advisory accelerates towards its target by at least `alo > 0`.
-/
@[reducible]
def Bounds (rp hp rv alo : ℝ) : Prop := 0 ≤ rp ∧ 0 < hp ∧ 0 ≤ rv ∧ 0 < alo

end ACASX
