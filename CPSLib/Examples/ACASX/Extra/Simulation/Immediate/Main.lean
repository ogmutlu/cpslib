import CPSLib.Examples.ACASX.Extra.Simulation.Immediate.Refinement
import Lean.Data.Json

/-!
# Model 1 maneuver scenarios

Run with `lake env lean --run CPSLib/Examples/ACASX/Extra/Simulation/Immediate/Main.lean`.
Use `--output DIR` to export accepted executions of the exact Q program as JSON.
Choices below are actual HP iterations, rather than a numerical sampling grid.
-/

open ACASX.Direct

namespace ACASX.Extra.Immediate.Simulation

/-! ## Visualization expressions

Lean supplies trajectory coefficients and a parameterized transcription of `LexplQ`.
The browser evaluates these with generic interpreters. No export correspondence
proof is claimed; serialization and rendering are outside the refinement guarantee.
-/

inductive RegionExpr where
  | constant : ℚ → RegionExpr
  | variable : String → RegionExpr
  | add : RegionExpr → RegionExpr → RegionExpr
  | sub : RegionExpr → RegionExpr → RegionExpr
  | mul : RegionExpr → RegionExpr → RegionExpr
  | div : RegionExpr → RegionExpr → RegionExpr
  | minimum : RegionExpr → RegionExpr → RegionExpr
  | maximum : RegionExpr → RegionExpr → RegionExpr

instance : OfNat RegionExpr n := ⟨.constant n⟩
instance : Add RegionExpr := ⟨.add⟩
instance : Sub RegionExpr := ⟨.sub⟩
instance : Mul RegionExpr := ⟨.mul⟩
instance : Div RegionExpr := ⟨.div⟩
instance : Neg RegionExpr := ⟨fun x => .sub 0 x⟩

inductive RegionTest where
  | truth : RegionTest
  | lt : RegionExpr → RegionExpr → RegionTest
  | le : RegionExpr → RegionExpr → RegionTest
  | both : RegionTest → RegionTest → RegionTest
  | either : RegionTest → RegionTest → RegionTest
  | implies : RegionTest → RegionTest → RegionTest

private def node (op : String) (args : List Lean.Json) : Lean.Json :=
  .arr ((.str op :: args).toArray)

def RegionExpr.json : RegionExpr → Lean.Json
  | .constant q => node "const" [.str s!"{q}"]
  | .variable name => node "var" [.str name]
  | .add a b => node "add" [a.json, b.json]
  | .sub a b => node "sub" [a.json, b.json]
  | .mul a b => node "mul" [a.json, b.json]
  | .div a b => node "div" [a.json, b.json]
  | .minimum a b => node "min" [a.json, b.json]
  | .maximum a b => node "max" [a.json, b.json]

def RegionTest.json : RegionTest → Lean.Json
  | .truth => node "true" []
  | .lt a b => node "lt" [a.json, b.json]
  | .le a b => node "le" [a.json, b.json]
  | .both a b => node "and" [a.json, b.json]
  | .either a b => node "or" [a.json, b.json]
  | .implies a b => node "implies" [a.json, b.json]

private def allTests (tests : List RegionTest) : RegionTest :=
  tests.foldr .both .truth

/-- Parameterized region in `(r,h,v)`, with parameters and advisory substituted in Lean.
This is a visualization transcription of `LexplQ`, not a new proved characterization. -/
def loSafeExpression (p : Parameters) (advisory : AdvisoryQ) : RegionTest :=
  let rp := RegionExpr.constant p.rp
  let hp := RegionExpr.constant p.hp
  let rv := RegionExpr.constant p.rv
  let alo := RegionExpr.constant p.alo
  let r := RegionExpr.variable "r"
  let h := RegionExpr.variable "h"
  let v := RegionExpr.variable "v"
  let w := RegionExpr.constant (sign advisory.direction)
  let vlo := RegionExpr.constant advisory.target
  let m := RegionExpr.minimum 0 (w * v)
  let M := RegionExpr.maximum 0 (w * (vlo - v))
  let lessEqual := RegionTest.le
  let lessThan := RegionTest.lt
  let conjunction := RegionTest.both
  let imp := RegionTest.implies
  conjunction
    (imp (lessEqual 0 (w * vlo)) (allTests [
      imp (conjunction (lessEqual (-rp) r) (lessThan r (-rp - rv * m / alo)))
        (lessThan (w * rv * rv * h)
          (alo / 2 * ((r + rp) * (r + rp)) + w * rv * v * (r + rp) - rv * rv * hp)),
      imp (conjunction (lessEqual (-rp - rv * m / alo) r) (lessEqual r (rp - rv * m / alo)))
        (lessThan (w * h) (-(m * m) / (2 * alo) - hp)),
      imp (conjunction (lessThan (rp - rv * m / alo) r) (lessEqual r (rp + rv * M / alo)))
        (lessThan (w * rv * rv * h)
          (alo / 2 * ((r - rp) * (r - rp)) + w * rv * v * (r - rp) - rv * rv * hp)),
      imp (lessThan (rp + rv * M / alo) r)
        (.either (conjunction (lessEqual rv 0) (lessEqual 0 rv))
          (lessThan (w * rv * h)
            (w * vlo * (r - rp) - rv * M * M / (2 * alo) - rv * hp)))]))
    (imp (lessThan (w * vlo) 0) (allTests [
      imp (conjunction (lessEqual (-rp) r) (lessThan r (-rp + rv * M / alo)))
        (lessThan (w * rv * rv * h)
          (alo / 2 * ((r + rp) * (r + rp)) + w * rv * v * (r + rp) - rv * rv * hp)),
      imp (lessEqual (-rp + rv * M / alo) r)
        (.either (allTests [lessEqual rv 0, lessEqual 0 rv, lessThan rp r])
          (lessThan (w * rv * h)
            (w * vlo * (r + rp) - rv * M * M / (2 * alo) - rv * hp)))]))

/-- Ascending coefficients of polynomials in local segment time. -/
def trajectoryJson (p : Parameters) (state : State) (choice : Choice) : Lean.Json :=
  let coefficients (qs : List ℚ) : Lean.Json :=
    .arr (qs.map (fun q => Lean.Json.str s!"{q}")).toArray
  .mkObj [
    ("r", coefficients [state.r, -p.rv]),
    ("h", coefficients [state.h, -state.v, -choice.acceleration / 2]),
    ("v", coefficients [state.v, choice.acceleration])]

/-! ## Continuous segment JSON export -/

private def rationalJson (q : ℚ) : Lean.Json := .str s!"{q}"

private def stateJson (s : State) : Lean.Json :=
  .mkObj [("r", rationalJson s.r), ("h", rationalJson s.h), ("v", rationalJson s.v)]

private def advisoryJson (advisory : AdvisoryQ) : Lean.Json :=
  .mkObj [
    ("direction", .str (match advisory.direction with | .up => "up" | .down => "down")),
    ("target", rationalJson advisory.target)]

/-- Classify endpoint collisions according to the conjunction of initial safety assumptions. -/
def classifyOutcome (initialSafe collision : Bool) : String :=
  if collision then
    if initialSafe then "safety_violation" else "counterexample"
  else if initialSafe then "safe" else "execution"

/-- Export successful Q executions, recording which safety assumptions hold. -/
def exportSimulation (name : String) (p : Parameters) (initial : State)
    (advisory : AdvisoryQ) (choices : List Choice) : Option Lean.Json := do
  let trace ← immediateResponseProgQ p.rp p.hp p.rv p.alo initial advisory choices
  let mut state := initial
  let mut active := advisory
  let mut elapsed : ℚ := 0
  let mut segments : Array Lean.Json := #[]
  for entry in trace do
    let choice := entry.choice
    active := choice.advisoryAfter active
    segments := segments.push (.mkObj [
      ("start_time", rationalJson elapsed),
      ("duration", rationalJson choice.duration),
      ("initial", stateJson state),
      ("after", stateJson entry.after),
      ("acceleration", rationalJson choice.acceleration),
      ("polynomials", trajectoryJson p state choice),
      ("lo_safe", (loSafeExpression p active).json),
      ("advisory", advisoryJson active),
      ("replaced", .bool choice.replacement.isSome)])
    elapsed := elapsed + choice.duration
    state := entry.after
  let collision := decide (|state.r| ≤ p.rp ∧ |state.h| ≤ p.hp)
  let bounds := decide (BoundsQ p)
  let lexpl := decide (LexplQ p initial advisory)
  let safe := decide (BoundsQ p ∧ LexplQ p initial advisory)
  let proofNamespace := "ACASX.Extra.Immediate.Simulation."
  let outcome := classifyOutcome safe collision
  return .mkObj [
    ("schema", .str "acasx-model1-segments-v2"),
    ("name", .str name),
    ("parameters", .mkObj [
      ("rp", rationalJson p.rp), ("hp", rationalJson p.hp),
      ("rv", rationalJson p.rv), ("alo", rationalJson p.alo)]),
    ("initial", stateJson initial),
    ("initial_advisory", advisoryJson advisory),
    ("initial_lo_safe", (loSafeExpression p advisory).json),
    ("verification", .mkObj [
      ("execution_theorem",
        if bounds then .str (proofNamespace ++ "progQ_refines_original") else .null),
      ("outcome", .str outcome),
      ("initial_safe_region", .bool safe),
      ("bounds_satisfied", .bool bounds),
      ("initial_lexpl", .bool lexpl),
      ("witness_time", if collision then rationalJson elapsed else .null)]),
    ("segments", .arr segments)]

/-! ## Supplied-choice maneuver scenarios -/

structure Scenario where
  name : String
  parameters : Parameters
  initial : State
  advisory : AdvisoryQ
  choices : List Choice

/-- Initially descending toward the intruder's altitude; recovery starts before crossing. -/
def lateRecovery : Scenario := {
  name := "late_recovery_with_reversals"
  parameters := ⟨2, 1, 3 / 2, 1 / 2⟩
  initial := ⟨12, 17 / 5, -1⟩
  advisory := ⟨.up, 5 / 2⟩
  choices := [
    { acceleration := 1 / 2, duration := 1 },
    { replacement := some ⟨.up, 3⟩, acceleration := 1 / 2, duration := 1 },
    { acceleration := 3 / 5, duration := 1 / 2 },
    { replacement := some ⟨.up, 5 / 2⟩, acceleration := 1 / 2, duration := 3 / 2 },
    { acceleration := 1 / 2, duration := 1 },
    { acceleration := 3 / 4, duration := 1 },
    { acceleration := 1 / 2, duration := 1 },
    { acceleration := -1 / 5, duration := 1 },
    { acceleration := 0, duration := 2 },
    { replacement := some ⟨.down, -3 / 4⟩, acceleration := -1, duration := 2 },
    { acceleration := -3 / 4, duration := 11 / 5 },
    { acceleration := 0, duration := 1 },
    { replacement := some ⟨.up, 1⟩, acceleration := 1, duration := 5 / 2 },
    { acceleration := 0, duration := 1 }] }

/-- Horizontal overlap starts immediately; vertical approach must first be arrested. -/
def closeRecovery : Scenario := {
  name := "close_converging_recovery"
  parameters := ⟨2, 1, 1, 1 / 2⟩
  initial := ⟨1 / 2, -6 / 5, -2 / 5⟩
  advisory := ⟨.up, 0⟩
  choices := [
    { acceleration := 1 / 2, duration := 2 / 5 },
    { replacement := some ⟨.up, 1 / 2⟩, acceleration := 1 / 2, duration := 5 / 2 / 5 },
    { acceleration := 3 / 4, duration := 2 / 3 },
    { acceleration := 1 / 4, duration := 1 / 5 },
    { acceleration := 1 / 2, duration := 1 / 2 },
    { replacement := some ⟨.up, 1⟩, acceleration := 1 / 2, duration := 3 / 5 },
    { acceleration := 0, duration := 1 },
    { replacement := some ⟨.down, -1 / 2⟩, acceleration := -3 / 4, duration := 11 / 5 },
    { acceleration := 0, duration := 1 / 2 },
    { replacement := some ⟨.up, 1 / 2⟩, acceleration := 1 / 2, duration := 5 / 2 },
    { acceleration := -1 / 4, duration := 1 / 2 },
    { acceleration := 1 / 2, duration := 1 / 2 }] }

/-- Reflect the encounter and all vertical choices, retaining horizontal geometry. -/
def Scenario.mirror (s : Scenario) (name : String) : Scenario :=
  let flip (a : AdvisoryQ) : AdvisoryQ :=
    ⟨(match a.direction with | .up => .down | .down => .up), -a.target⟩
  { s with name := name
           initial := ⟨s.initial.r, -s.initial.h, -s.initial.v⟩
           advisory := flip s.advisory
           choices := s.choices.map fun c =>
             { c with acceleration := -c.acceleration, replacement := c.replacement.map flip } }

/-- Multiple compliant accelerations lead to collision when initial safety is omitted. -/
def maneuverCollision : Scenario := {
  name := "maneuvering_collision_without_initial_safety"
  parameters := ⟨2, 1, 1, 1 / 2⟩
  initial := ⟨8, 5 / 2, 0⟩
  advisory := ⟨.up, -2⟩
  choices := [
    { acceleration := 1, duration := 1 },
    { acceleration := -1, duration := 1 },
    { acceleration := 1 / 2, duration := 2 },
    { acceleration := -1 / 2, duration := 1 },
    { acceleration := -1, duration := 1 },
    { acceleration := 1 / 2, duration := 1 },
    { acceleration := 0, duration := 1 }] }

/-- Q-only bounds ablation: Lexpl holds, but negative closing speed violates BoundsQ.
The choices still execute and collide; no R/HP refinement claim is made. -/
def collisionWithoutBounds : Scenario :=
  { maneuverCollision with
    name := "collision_without_parameter_bounds"
    parameters := ⟨2, 1, -1, 1 / 2⟩
    initial := ⟨-8, 5 / 2, 0⟩ }

def scenarios : List Scenario := [lateRecovery,
  lateRecovery.mirror "late_descent_with_reversals", closeRecovery,
  closeRecovery.mirror "close_descending_recovery", maneuverCollision, collisionWithoutBounds]

private def exportScenario (s : Scenario) (output : Option System.FilePath) : IO Unit := do
  let p := s.parameters
  match exportSimulation s.name p s.initial s.advisory s.choices with
  | none =>
    for n in List.range (s.choices.length + 1) do
      if (immediateResponseProgQ p.rp p.hp p.rv p.alo s.initial s.advisory
          (s.choices.take n)).isNone then
        throw (IO.userError s!"{s.name}: Q rejected prefix of length {n}")
  | some json =>
    if let some directory := output then
      IO.FS.writeFile (directory / s!"{s.name}.segments.json") (json.pretty ++ "\n")
    IO.println s!"{s.name}: {s.choices.length} accepted segments"

def run (args : List String) : IO Unit := do
  let output ← match args with
    | [] => pure none
    | ["--output", directory] => pure (some (System.FilePath.mk directory))
    | _ => throw (IO.userError "usage: [--output DIR]")
  if let some directory := output then IO.FS.createDirAll directory
  for s in scenarios do exportScenario s output

end ACASX.Extra.Immediate.Simulation

def main (args : List String) : IO Unit := ACASX.Extra.Immediate.Simulation.run args
