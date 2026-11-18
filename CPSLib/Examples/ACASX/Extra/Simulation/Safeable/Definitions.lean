import CPSLib.Examples.ACASX.Extra.Simulation.Immediate.Definitions

/-!
# Executable data and explicit safeability guard for Model 5

The guard transcribes `ExplicitFormulations.Model.CexplSafeable` over rational arithmetic.
The Q program uses ordinary rational arithmetic and decidable predicates.
`Refinement.lean` relates the executable program to its real counterpart.
Visualization expressions live separately in `Main.lean`.
-/

namespace ACASX.Extra.Safeable.Simulation

abbrev State := Immediate.Simulation.State
abbrev Command := Immediate.Simulation.Command

structure Parameters where
  rp : ℚ
  hp : ℚ
  rv : ℚ
  alo : ℚ
  aup : ℚ
  horizon : ℚ
  vloEx : ℚ
  vupEx : ℚ
  deriving Repr

structure AdvisoryQ where
  direction : Direction
  lower : ℚ
  upper : ℚ
  deriving Repr, DecidableEq

structure TimedState where
  encounter : State
  clock : ℚ
  deriving Repr, DecidableEq

structure Round where
  advisory : AdvisoryQ
  flights : List Command
  deriving Repr

structure FlightEntry where
  command : Command
  after : TimedState
  deriving Repr

structure Entry where
  advisory : AdvisoryQ
  before : TimedState
  after : TimedState
  flights : List FlightEntry
  deriving Repr

/-- Bounds used by the Model 5 safety statement, plus a nonnegative horizon. -/
def BoundsQ (p : Parameters) : Prop :=
  Immediate.Simulation.BoundsQ ⟨p.rp,p.hp,p.rv,p.alo⟩ ∧ p.alo ≤ p.aup ∧ 0 ≤ p.horizon
instance (p : Parameters) : Decidable (BoundsQ p) := inferInstanceAs (Decidable (_ ∧ _))

/-- Scalar form of `Advisory.shortfallOf`, used in the paper’s polynomial formulas. -/
@[reducible]
def maxI (v w target : ℚ) : ℚ := max 0 (w * (target - v))

/-- Fig. 3 : L⁻¹_expl -/
@[reducible]
def Lexpl (rp hp rv alo r h v w vlo : ℚ) : Prop :=
  let m := min 0 (w * v)
  let M := maxI v w vlo
  (0 ≤ w * vlo →
    -- case1 -> bound1
    ((-rp ≤ r ∧ r < -rp - rv * m / alo) →
      w * rv ^ 2 * h < alo / 2 * (r + rp) ^ 2 + w * rv * v * (r + rp) - rv ^ 2 * hp) ∧
    -- case2 -> bound2
    ((-rp - rv * m / alo ≤ r ∧ r ≤ rp - rv * m / alo) →
      w * h < -(m ^ 2) / (2 * alo) - hp) ∧
    -- case3 -> bound3
    ((rp - rv * m / alo < r ∧ r ≤ rp + rv * M / alo) →
      w * rv ^ 2 * h < alo / 2 * (r - rp) ^ 2 + w * rv * v * (r - rp) - rv ^ 2 * hp) ∧
    -- case4 -> bound4
    (rp + rv * M / alo < r →
      rv = 0 ∨ w * rv * h < w * vlo * (r - rp) - rv * M ^ 2 / (2 * alo) - rv * hp)
  ) ∧
  (w * vlo < 0 →
    -- case5 -> bound5
    ((-rp ≤ r ∧ r < -rp + rv * M / alo) →
      w * rv ^ 2 * h < alo / 2 * (r + rp) ^ 2 + w * rv * v * (r + rp) - rv ^ 2 * hp) ∧
    -- case6 -> bound6
    (-rp + rv * M / alo ≤ r →
      (rv = 0 ∧ rp < r) ∨
        w * rv * h < w * vlo * (r + rp) - rv * M ^ 2 / (2 * alo) - rv * hp)
  )

/-- Fig. 10: cases 1--6, truncated at the advisory horizon. -/
@[reducible]
def LexplBounded (rp hp rv alo tl r h v w vlo : ℚ) : Prop :=
  let m := min 0 (w * v)
  let M := maxI v w vlo
  (0 ≤ w * vlo →
    -- case1 -> bound1
    ((-rp ≤ r ∧ r < -rp - rv * m / alo) ∧ (tl < 0 ∨ r ≤ -rp + rv * tl) →
      w * rv ^ 2 * h < alo / 2 * (r + rp) ^ 2 + w * rv * v * (r + rp) - rv ^ 2 * hp) ∧
    -- case2 -> bound2
    ((-rp - rv * m / alo ≤ r ∧ r ≤ rp - rv * m / alo) ∧ (tl < 0 ∨ -m / alo ≤ tl) →
      w * h < -(m ^ 2) / (2 * alo) - hp) ∧
    -- case3 -> bound3
    ((rp - rv * m / alo < r ∧ r ≤ rp + rv * M / alo) ∧ (tl < 0 ∨ r ≤ rp + rv * tl) →
      w * rv ^ 2 * h < alo / 2 * (r - rp) ^ 2 + w * rv * v * (r - rp) - rv ^ 2 * hp) ∧
    -- case4 -> bound4
    (rp + rv * M / alo < r ∧ (tl < 0 ∨ r ≤ rp + rv * tl) →
      rv = 0 ∨ w * rv * h < w * vlo * (r - rp) - rv * M ^ 2 / (2 * alo) - rv * hp)
  ) ∧
  (w * vlo < 0 →
    -- case5 -> bound5
    ((-rp ≤ r ∧ r < -rp + rv * M / alo) ∧ (tl < 0 ∨ r ≤ -rp + rv * tl) →
      w * rv ^ 2 * h < alo / 2 * (r + rp) ^ 2 + w * rv * v * (r + rp) - rv ^ 2 * hp) ∧
    -- case6 -> bound6
    (-rp + rv * M / alo ≤ r ∧ (tl < 0 ∨ r < -rp + rv * tl) →
      (rv = 0 ∧ rp < r) ∨
        w * rv * h < w * vlo * (r + rp) - rv * M ^ 2 / (2 * alo) - rv * hp)
  )

/-- Fig. 10: cases 10--14, truncated at the advisory horizon. -/
@[reducible]
def UexplBounded (rp hp rv aup tl r h v w vup : ℚ) : Prop :=
  let M := maxI v w vup
  let V := max (w * vup) (w * v)
  (0 < V →
    -- case10 -> bound10
    ((-rp ≤ r ∧ r ≤ rp) → hp < w * h) ∧
    -- case11 -> bound11
    ((rp < r ∧ r ≤ rp + rv * M / aup) ∧ (tl < 0 ∨ r ≤ rp + rv * tl) →
      aup / 2 * (r - rp) ^ 2 + w * rv * v * (r - rp) + rv ^ 2 * hp < w * rv ^ 2 * h) ∧
    -- case12 -> bound12
    ((-rp ≤ r ∧ r < -rp + rv * M / aup) ∧ (tl < 0 ∨ r ≤ -rp + rv * tl) →
      aup / 2 * (r + rp) ^ 2 + w * rv * v * (r + rp) + rv ^ 2 * hp < w * rv ^ 2 * h) ∧
    -- case13 -> bound13
    (-rp + rv * M / aup ≤ r ∧ (tl < 0 ∨ r < -rp + rv * tl) →
      (rv = 0 ∧ rp < r) ∨ V * (r + rp) - rv * M ^ 2 / (2 * aup) + rv * hp < w * rv * h)
  ) ∧
  (V ≤ 0 →
    -- case10 -> bound10
    ((-rp ≤ r ∧ r ≤ rp) → hp < w * h) ∧
    -- case11 -> bound11
    ((rp < r ∧ r ≤ rp + rv * M / aup) ∧ (tl < 0 ∨ r ≤ rp + rv * tl) →
      aup / 2 * (r - rp) ^ 2 + w * rv * v * (r - rp) + rv ^ 2 * hp < w * rv ^ 2 * h) ∧
    -- case14 -> bound14
    (rp + rv * M / aup < r ∧ (tl < 0 ∨ r ≤ rp + rv * tl) →
      rv = 0 ∨ V * (r - rp) - rv * M ^ 2 / (2 * aup) + rv * hp < w * rv * h)
  )

/-- Fig. 12 lower endpoint height and velocity, following `condImplSafeableLo`
in `AcasXSafeable.scala` (lines 363--374), for `0 ≤ tl` and initial clock zero.
The accelerating height uses the initial velocity `v`, as in the supplement. -/
def lowerExit (alo tl v w vlo : ℚ) : ℚ × ℚ :=
  if tl < maxI v w vlo / alo then
    (w * alo / 2 * tl ^ 2 + v * tl, w * alo * tl + v)
  else
    (vlo * tl - w * maxI v w vlo ^ 2 / (2 * alo), vlo)

/-- Fig. 12 nominal upper endpoint height and velocity, following `condImplSafeableUp`
in `AcasXSafeable.scala` (lines 382--393), for `0 ≤ tl` and initial clock zero.
The accelerating height uses `v`; the final speed is equivalent for `(w = -1 ∨ w = 1)`. -/
def upperExit (aup tl v w vup : ℚ) : ℚ × ℚ :=
  if tl < maxI v w vup / aup then
    (w * aup / 2 * tl ^ 2 + v * tl, w * aup * tl + v)
  else
    (w * max (w * vup) (w * v) * tl - w * maxI v w vup ^ 2 / (2 * aup),
      w * max (w * vup) (w * v))

/-- Fig. 12 explicit lower safeable region; intentionally uses the unhatted part.
The follow-up endpoint follows `condImplSafeableLo` in `AcasXSafeable.scala`.
The supplement does not formalize this explicit safeable region. -/
@[reducible]
def LexplSafeable (rp hp rv alo tl r h v w vlo vloEx : ℚ) : Prop :=
  let ex := lowerExit alo tl v w vlo
  LexplBounded rp hp rv alo tl r h v w vlo ∧
    Lexpl rp hp rv alo (r - rv * tl) (h - ex.1) ex.2 w vloEx

/-- Fig. 12 explicit upper safeable region, followed by a reversal.
The endpoint and reversed-sense follow-up follow `condImplSafeableUp` in
`AcasXSafeable.scala`; the supplement does not formalize the explicit region. -/
@[reducible]
def UexplSafeable (rp hp rv alo aup tl r h v w vup vupEx : ℚ) : Prop :=
  let ex := upperExit aup tl v w vup
  UexplBounded rp hp rv aup tl r h v w vup ∧
    Lexpl rp hp rv alo (r - rv * tl) (h - ex.1) ex.2 (-w) vupEx

/-- Corrected Fig. 12 explicit two-sided safeable region. -/
@[reducible]
def CexplSafeable (rp hp rv alo aup tl r h v w vlo vloEx vup vupEx : ℚ) : Prop :=
  LexplSafeable rp hp rv alo tl r h v w vlo vloEx ∨
    UexplSafeable rp hp rv alo aup tl r h v w vup vupEx

instance (rp hp rv alo r h v w vlo : ℚ) : Decidable (Lexpl rp hp rv alo r h v w vlo) := by
  unfold Lexpl
  dsimp only
  exact inferInstanceAs (Decidable (_ ∧ _))

-- These larger finite predicates exceed the default synthesis size of 128 instances.
-- Increase only the construction budget; the decision procedures remain computable.
set_option synthInstance.maxSize 1024 in
instance (rp hp rv alo tl r h v w vlo : ℚ) :
    Decidable (LexplBounded rp hp rv alo tl r h v w vlo) := by
  unfold LexplBounded
  dsimp only
  exact inferInstanceAs (Decidable (_ ∧ _))

set_option synthInstance.maxSize 1024 in
instance (rp hp rv aup tl r h v w vup : ℚ) :
    Decidable (UexplBounded rp hp rv aup tl r h v w vup) := by
  unfold UexplBounded
  dsimp only
  exact inferInstanceAs (Decidable (_ ∧ _))

instance (rp hp rv alo tl r h v w vlo vloEx : ℚ) :
    Decidable (LexplSafeable rp hp rv alo tl r h v w vlo vloEx) := by
  unfold LexplSafeable
  dsimp only
  infer_instance

instance (rp hp rv alo aup tl r h v w vup vupEx : ℚ) :
    Decidable (UexplSafeable rp hp rv alo aup tl r h v w vup vupEx) := by
  unfold UexplSafeable
  dsimp only
  infer_instance

instance (rp hp rv alo aup tl r h v w vlo vloEx vup vupEx : ℚ) :
    Decidable (CexplSafeable rp hp rv alo aup tl r h v w vlo vloEx vup vupEx) := by
  unfold CexplSafeable
  infer_instance

/-- Ordinary rational evaluation of the explicit safeable guard at the supplied clock. -/
def SafeableQ (p : Parameters) (s : TimedState) (advisory : AdvisoryQ) : Bool :=
  decide (CexplSafeable p.rp p.hp p.rv p.alo p.aup (p.horizon-s.clock)
    s.encounter.r s.encounter.h s.encounter.v
    (Immediate.Simulation.sign advisory.direction) advisory.lower p.vloEx advisory.upper p.vupEx)

/-- Two-sided pilot compliance, evaluated at both flight boundaries by the Q program. -/
def Complies (p : Parameters) (advisory : AdvisoryQ) (v a : ℚ) : Prop :=
  let w := Immediate.Simulation.sign advisory.direction
  (w*advisory.lower ≤ w*v ∨ p.alo ≤ w*a) ∧
    ((w*v ≤ w*advisory.upper ∧ w*a ≤ p.aup) ∨ w*a ≤ 0)
instance (p : Parameters) (advisory : AdvisoryQ) (v a : ℚ) :
    Decidable (Complies p advisory v a) := inferInstanceAs (Decidable (_ ∧ _))

end ACASX.Extra.Safeable.Simulation
