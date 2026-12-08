import CPSLib.Examples.ACASX.Direct.Model
import Mathlib.Data.Rat.Cast.Order

/-!
# Rational data and predicates for Model 1

States, supplied choices, parameter bounds, the explicit replacement guard, and
flight compliance. Read `immediateResponseProgQ` in `Progs.lean` for the executable
program. The reference update and `finish` support proofs and trace consumers.
-/

open ACASX.Direct

namespace ACASX.Extra.Immediate.Simulation

structure State where
  r : ℚ
  h : ℚ
  v : ℚ
  deriving DecidableEq, Repr

structure AdvisoryQ where
  direction : Direction
  target : ℚ
  deriving DecidableEq, Repr

def State.toReal (state : State) : Encounter := ⟨state.r, state.h, state.v⟩

def AdvisoryQ.toReal (advisory : AdvisoryQ) : Advisory :=
  ⟨advisory.direction, advisory.target⟩

structure Parameters where
  rp : ℚ
  hp : ℚ
  rv : ℚ
  alo : ℚ
  deriving DecidableEq, Repr

def BoundsQ (p : Parameters) : Prop := 0 ≤ p.rp ∧ 0 < p.hp ∧ 0 ≤ p.rv ∧ 0 < p.alo

instance (p : Parameters) : Decidable (BoundsQ p) := inferInstanceAs (Decidable (_ ∧ _))

structure Command where
  acceleration : ℚ
  duration : ℚ
  deriving DecidableEq, Repr

/-- `none` supplies `replace = false`; `some next` supplies `true` and the new advisory. -/
structure Choice extends Command where
  replacement : Option AdvisoryQ := none
  deriving DecidableEq, Repr

def Choice.advisoryAfter (choice : Choice) (current : AdvisoryQ) : AdvisoryQ :=
  choice.replacement.getD current

/-- Real-valued supplied choice for the real program `immediateResponseProgR`. -/
structure ChoiceR where
  acceleration : ℝ
  duration : ℝ
  replacement : Option Advisory := none

def ChoiceR.advisoryAfter (choice : ChoiceR) (current : Advisory) : Advisory :=
  choice.replacement.getD current

def Choice.toReal (choice : Choice) : ChoiceR :=
  ⟨choice.acceleration, choice.duration, choice.replacement.map AdvisoryQ.toReal⟩

/-- Each returned entry records the supplied choice and its actual resulting encounter. -/
structure Entry where
  choice : Choice
  after : State
  deriving DecidableEq, Repr

def sign : Direction → ℚ
  | .up => 1
  | .down => -1

/-- The six cases of the original `ACASX.Lexpl`, evaluated exactly over rationals. -/
def LexplQ (p : Parameters) (state : State) (advisory : AdvisoryQ) : Prop :=
  let rp := p.rp; let hp := p.hp; let rv := p.rv; let alo := p.alo
  let r := state.r; let h := state.h; let v := state.v
  let w := sign advisory.direction; let vlo := advisory.target
  let m := min 0 (w * v)
  let M := max 0 (w * (vlo - v))
  (0 ≤ w * vlo →
    ((-rp ≤ r ∧ r < -rp - rv * m / alo) →
      w * rv ^ 2 * h < alo / 2 * (r + rp) ^ 2 + w * rv * v * (r + rp) - rv ^ 2 * hp) ∧
    ((-rp - rv * m / alo ≤ r ∧ r ≤ rp - rv * m / alo) →
      w * h < -(m ^ 2) / (2 * alo) - hp) ∧
    ((rp - rv * m / alo < r ∧ r ≤ rp + rv * M / alo) →
      w * rv ^ 2 * h < alo / 2 * (r - rp) ^ 2 + w * rv * v * (r - rp) - rv ^ 2 * hp) ∧
    (rp + rv * M / alo < r →
      rv = 0 ∨ w * rv * h < w * vlo * (r - rp) - rv * M ^ 2 / (2 * alo) - rv * hp)) ∧
  (w * vlo < 0 →
    ((-rp ≤ r ∧ r < -rp + rv * M / alo) →
      w * rv ^ 2 * h < alo / 2 * (r + rp) ^ 2 + w * rv * v * (r + rp) - rv ^ 2 * hp) ∧
    (-rp + rv * M / alo ≤ r →
      (rv = 0 ∧ rp < r) ∨
        w * rv * h < w * vlo * (r + rp) - rv * M ^ 2 / (2 * alo) - rv * hp))

instance (p : Parameters) (state : State) (advisory : AdvisoryQ) :
    Decidable (LexplQ p state advisory) := by
  unfold LexplQ
  infer_instance

/-- The original lower response condition, over executable rational data. -/
def Complies (advisory : AdvisoryQ) (alo v a : ℚ) : Prop :=
  sign advisory.direction * advisory.target ≤ sign advisory.direction * v ∨
    alo ≤ sign advisory.direction * a

instance (advisory : AdvisoryQ) (alo v a : ℚ) : Decidable (Complies advisory alo v a) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Exact solution for one constant-acceleration command. -/
def exactStep (rv : ℚ) (state : State) (cmd : Command) : State :=
  ⟨state.r - rv * cmd.duration,
    state.h - state.v * cmd.duration - cmd.acceleration * cmd.duration ^ 2 / 2,
    state.v + cmd.acceleration * cmd.duration⟩

/-- The boundary reached after a prefix of returned trace entries. -/
def finish : State → AdvisoryQ → List Entry → State × AdvisoryQ
  | state, advisory, [] => (state, advisory)
  | _, advisory, entry :: rest =>
    finish entry.after (entry.choice.advisoryAfter advisory) rest

end ACASX.Extra.Immediate.Simulation
