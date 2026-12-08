import CPSLib.Examples.ACASX.Extra.Simulation.Safeable.Refinement
import Lean.Data.Json

/-!
# Model 5 scenarios and visualization export

Run this file with `--output DIR`. Exports retain every advisory-selection round,
including rounds with no flights. The program equivalence in `Refinement.lean`
covers final timed results. Exported regions remain an unproved transcription.
-/

open ACASX.Direct

namespace ACASX.Extra.Safeable.Simulation

/-! ## Visualization expressions (not used by the Q program) -/

inductive RegionExpr where
  | constant : ℚ → RegionExpr
  | variable : String → RegionExpr
  | add : RegionExpr → RegionExpr → RegionExpr
  | sub : RegionExpr → RegionExpr → RegionExpr
  | mul : RegionExpr → RegionExpr → RegionExpr
  | div : RegionExpr → RegionExpr → RegionExpr
  | ifLt : RegionExpr → RegionExpr → RegionExpr → RegionExpr → RegionExpr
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
  | .ifLt a b c d => node "if_lt" [a.json,b.json,c.json,d.json]
  | .minimum a b => node "min" [a.json, b.json]
  | .maximum a b => node "max" [a.json, b.json]

def RegionTest.json : RegionTest → Lean.Json
  | .truth => node "true" []
  | .lt a b => node "lt" [a.json, b.json]
  | .le a b => node "le" [a.json, b.json]
  | .both a b => node "and" [a.json, b.json]
  | .either a b => node "or" [a.json, b.json]
  | .implies a b => node "implies" [a.json, b.json]

private def allTests (tests : List RegionTest) : RegionTest := tests.foldr .both .truth
private abbrev E := RegionExpr
private abbrev P := RegionTest
private def le := RegionTest.le
private def lt := RegionTest.lt
private def andP := RegionTest.both
private def orP := RegionTest.either
private def imp := RegionTest.implies
private def eqP (a b : E) : P := andP (le a b) (le b a)
private def sq (a : E) : E := a * a

/-- Fig. 10 lower bounded region; a negative horizon denotes the unlimited formula. -/
def lowerRegion (rp hp rv alo tl r h v w vlo : E) : P :=
  let m := RegionExpr.minimum 0 (w*v)
  let M := RegionExpr.maximum 0 (w*(vlo-v))
  let before (edge : E) := orP (lt tl 0) (le r (edge+rv*tl))
  andP
    (imp (le 0 (w*vlo)) (allTests [
      imp (andP (andP (le (-rp) r) (lt r (-rp-rv*m/alo))) (before (-rp)))
        (lt (w*sq rv*h) (alo/2*sq (r+rp)+w*rv*v*(r+rp)-sq rv*hp)),
      imp (andP (andP (le (-rp-rv*m/alo) r) (le r (rp-rv*m/alo)))
          (orP (lt tl 0) (le (-m/alo) tl)))
        (lt (w*h) (-sq m/(2*alo)-hp)),
      imp (andP (andP (lt (rp-rv*m/alo) r) (le r (rp+rv*M/alo))) (before rp))
        (lt (w*sq rv*h) (alo/2*sq (r-rp)+w*rv*v*(r-rp)-sq rv*hp)),
      imp (andP (lt (rp+rv*M/alo) r) (before rp))
        (orP (eqP rv 0) (lt (w*rv*h) (w*vlo*(r-rp)-rv*sq M/(2*alo)-rv*hp)))]))
    (imp (lt (w*vlo) 0) (allTests [
      imp (andP (andP (le (-rp) r) (lt r (-rp+rv*M/alo))) (before (-rp)))
        (lt (w*sq rv*h) (alo/2*sq (r+rp)+w*rv*v*(r+rp)-sq rv*hp)),
      imp (andP (le (-rp+rv*M/alo) r) (orP (lt tl 0) (lt r (-rp+rv*tl))))
        (orP (andP (eqP rv 0) (lt rp r))
          (lt (w*rv*h) (w*vlo*(r+rp)-rv*sq M/(2*alo)-rv*hp)))]))

/-- Fig. 10 upper bounded region, including the distinct upper endpoint cases. -/
def upperRegion (rp hp rv aup tl r h v w vup : E) : P :=
  let M := RegionExpr.maximum 0 (w*(vup-v))
  let V := RegionExpr.maximum (w*vup) (w*v)
  let before (edge : E) := orP (lt tl 0) (le r (edge+rv*tl))
  let first := [
    imp (andP (le (-rp) r) (le r rp)) (lt hp (w*h)),
    imp (andP (andP (lt rp r) (le r (rp+rv*M/aup))) (before rp))
      (lt (aup/2*sq (r-rp)+w*rv*v*(r-rp)+sq rv*hp) (w*sq rv*h))]
  andP
    (imp (lt 0 V) (allTests (first ++ [
      imp (andP (andP (le (-rp) r) (lt r (-rp+rv*M/aup))) (before (-rp)))
        (lt (aup/2*sq (r+rp)+w*rv*v*(r+rp)+sq rv*hp) (w*sq rv*h)),
      imp (andP (le (-rp+rv*M/aup) r) (orP (lt tl 0) (lt r (-rp+rv*tl))))
        (orP (andP (eqP rv 0) (lt rp r))
          (lt (V*(r+rp)-rv*sq M/(2*aup)+rv*hp) (w*rv*h)))])))
    (imp (le V 0) (allTests (first ++ [
      imp (andP (lt (rp+rv*M/aup) r) (before rp))
        (orP (eqP rv 0) (lt (V*(r-rp)-rv*sq M/(2*aup)+rv*hp) (w*rv*h)))])))

/-- Fig. 12: finite-horizon safety plus strengthening or reversal at its reference endpoint. -/
def safeableExpression (p : Parameters) (advisory : AdvisoryQ) : RegionTest :=
  let rp := RegionExpr.constant p.rp; let hp := RegionExpr.constant p.hp
  let rv := RegionExpr.constant p.rv
  let alo := RegionExpr.constant p.alo
  let aup := RegionExpr.constant p.aup
  let r := RegionExpr.variable "r"
  let h := RegionExpr.variable "h"
  let v := RegionExpr.variable "v"
  let tl := RegionExpr.constant p.horizon - RegionExpr.variable "t"
  let w := RegionExpr.constant (Immediate.Simulation.sign advisory.direction)
  let vlo := RegionExpr.constant advisory.lower; let vup := RegionExpr.constant advisory.upper
  let Mlo := RegionExpr.maximum 0 (w*(vlo-v)); let Mup := RegionExpr.maximum 0 (w*(vup-v))
  let V := RegionExpr.maximum (w*vup) (w*v)
  let hlo := RegionExpr.ifLt tl (Mlo/alo) (w*alo/2*sq tl+v*tl)
    (vlo*tl-w*sq Mlo/(2*alo))
  let vloEnd := RegionExpr.ifLt tl (Mlo/alo) (w*alo*tl+v) vlo
  let hup := RegionExpr.ifLt tl (Mup/aup) (w*aup/2*sq tl+v*tl)
    (w*V*tl-w*sq Mup/(2*aup))
  let vupEnd := RegionExpr.ifLt tl (Mup/aup) (w*aup*tl+v) (w*V)
  orP
    (andP (lowerRegion rp hp rv alo tl r h v w vlo)
      (lowerRegion rp hp rv alo (-1) (r-rv*tl) (h-hlo) vloEnd w (.constant p.vloEx)))
    (andP (upperRegion rp hp rv aup tl r h v w vup)
      (lowerRegion rp hp rv alo (-1) (r-rv*tl) (h-hup) vupEnd (-w) (.constant p.vupEx)))


private def rationalJson (q : ℚ) : Lean.Json := .str s!"{q}"
private def stateJson (s : State) : Lean.Json :=
  .mkObj [("r",rationalJson s.r),("h",rationalJson s.h),("v",rationalJson s.v)]
private def advisoryJson (a : AdvisoryQ) : Lean.Json :=
  .mkObj [("direction",.str (if a.direction = .up then "up" else "down")),
    ("target",rationalJson a.lower),("upper",rationalJson a.upper)]
private def coefficients (qs : List ℚ) : Lean.Json :=
  .arr (qs.map rationalJson).toArray
private def polynomials (p : Parameters) (s : TimedState) (c : Command) : Lean.Json :=
  .mkObj [("r",coefficients [s.encounter.r,-p.rv]),
    ("h",coefficients [s.encounter.h,-s.encounter.v,-c.acceleration/2]),
    ("v",coefficients [s.encounter.v,c.acceleration]),("t",coefficients [s.clock,1])]

/-- Export accepted Q rounds, clock resets, flights, and applicable theorem names. -/
def exportSimulation (name : String) (p : Parameters) (initial : TimedState)
    (advisory : AdvisoryQ) (rounds : List Round) : Option Lean.Json := do
  let trace ← safeableResponseProgQ p initial advisory rounds
  let mut segments : Array Lean.Json := #[]
  let mut selections : Array Lean.Json := #[]
  let mut state := initial
  let mut elapsed : ℚ := 0
  for (entry, roundIndex) in trace.zipIdx do
    selections := selections.push (.mkObj [
      ("time",rationalJson elapsed),("advisory",advisoryJson entry.advisory),
      ("clock_before",rationalJson state.clock),
      ("first_segment",Lean.toJson segments.size),
      ("flight_count",Lean.toJson entry.flights.length)])
    let active := entry.advisory
    state := { state with clock := 0 }
    for (flight, index) in entry.flights.zipIdx do
      let c := flight.command
      segments := segments.push (.mkObj [
        ("start_time",rationalJson elapsed),("duration",rationalJson c.duration),
        ("initial",stateJson state.encounter),("after",stateJson flight.after.encounter),
        ("acceleration",rationalJson c.acceleration),("advisory",advisoryJson active),
        ("replaced",.bool (index = 0)),("round",Lean.toJson roundIndex),
        ("clock_initial",rationalJson state.clock),
        ("clock_after",rationalJson flight.after.clock),
        ("polynomials",polynomials p state c),("lo_safe",(safeableExpression p active).json)])
      state := flight.after
      elapsed := elapsed + c.duration
  let (final, active) := finishQ initial advisory trace
  let bounds := decide (BoundsQ p)
  let region := SafeableQ p initial advisory
  let clock := decide (initial.clock ≤ p.horizon)
  let assumptions := bounds && region && clock
  let collision := decide (|final.encounter.r| ≤ p.rp ∧ |final.encounter.h| ≤ p.hp)
  let outcome := if collision then
      (if assumptions then "safety_violation" else "counterexample")
    else if assumptions then "safe" else "execution"
  return .mkObj [
    ("schema",.str "acasx-model5-segments-v1"),("name",.str name),
    ("parameters",.mkObj [("rp",rationalJson p.rp),("hp",rationalJson p.hp),
      ("rv",rationalJson p.rv),("alo",rationalJson p.alo),("aup",rationalJson p.aup),
      ("horizon",rationalJson p.horizon),("vlo_ex",rationalJson p.vloEx),
      ("vup_ex",rationalJson p.vupEx)]),
    ("initial",stateJson initial.encounter),("initial_clock",rationalJson initial.clock),
    ("initial_advisory",advisoryJson advisory),
    ("initial_lo_safe",(safeableExpression p advisory).json),
    ("final_advisory",advisoryJson active),("final_clock",rationalJson final.clock),
    ("final_lo_safe",(safeableExpression p active).json),
    ("rounds",.arr selections),("segments",.arr segments),
    ("verification",.mkObj [("outcome",.str outcome),
      ("execution_theorem",if bounds then .str (toString ``progQ_refines_original) else .null),
      ("safety_theorem",if assumptions && !collision then
        .str (toString ``accepted_endpoint_safe) else .null),
      ("refinement_proved",.bool bounds),("bounds_satisfied",.bool bounds),
      ("initial_safeable",.bool region),("clock_satisfied",.bool clock),
      ("initial_safe_region",.bool assumptions),
      ("witness_time",if collision then rationalJson elapsed else .null)])]

/-! ## Scenarios -/

structure Scenario where
  name : String
  parameters : Parameters
  initial : TimedState
  advisory : AdvisoryQ
  rounds : List Round

def recovery : Scenario := {
  name := "safeable_recovery_and_reselection"
  parameters := ⟨1,1,1,1/2,1,3,4,-4⟩
  initial := ⟨⟨8,2,-1⟩,0⟩
  advisory := ⟨.up,2,3⟩
  rounds := [
    ⟨⟨.up,2,3⟩,[⟨1/2,1⟩,⟨3/4,1⟩,⟨1/2,1⟩]⟩,
    ⟨⟨.up,2,3⟩,[⟨1/2,2⟩,⟨3/4,1⟩]⟩,
    ⟨⟨.up,2,3⟩,[⟨-1/4,1⟩,⟨1/2,1⟩,⟨0,1⟩]⟩,
    ⟨⟨.up,2,3⟩,[⟨0,1⟩]⟩,
    ⟨⟨.down,-1,-2⟩,[⟨-1,2⟩,⟨-1/2,1⟩]⟩] }

def Scenario.mirror (s : Scenario) (name : String) : Scenario :=
  let flip (a : AdvisoryQ) : AdvisoryQ :=
    ⟨(if a.direction = .up then .down else .up),-a.lower,-a.upper⟩
  { s with
    name := name
    parameters := { s.parameters with
      vloEx := -s.parameters.vloEx
      vupEx := -s.parameters.vupEx }
    initial := ⟨⟨s.initial.encounter.r,-s.initial.encounter.h,-s.initial.encounter.v⟩,
      s.initial.clock⟩
    advisory := flip s.advisory
    rounds := s.rounds.map fun r => ⟨flip r.advisory,
      r.flights.map fun c => { c with acceleration := -c.acceleration }⟩ }

def closeRecovery : Scenario := {
  name := "safeable_close_recovery_with_empty_rounds"
  parameters := ⟨1,1,1,1/2,1,3,3,-3⟩
  initial := ⟨⟨1/2,-13/10,-2/5⟩,1⟩
  advisory := ⟨.up,0,1⟩
  rounds := [
    ⟨⟨.up,0,1⟩,[]⟩,
    ⟨⟨.up,1/2,1⟩,[⟨1/2,4/5⟩,⟨1/2,1⟩,⟨0,1⟩]⟩,
    ⟨⟨.up,1/2,1⟩,[⟨1/2,1⟩,⟨0,1⟩,⟨-1/4,1/2⟩]⟩,
    ⟨⟨.up,0,1⟩,[]⟩] }

def diveThenClimb : Scenario := {
  name := "safeable_dive_then_climb"
  parameters := ⟨1,1,1,1/2,1,1,2,-2⟩
  initial := ⟨⟨13/4,-151/50,-9/10⟩,1/2⟩
  advisory := ⟨.up,-1,2⟩
  rounds := [
    ⟨⟨.up,-1,2⟩,[⟨-1/10,1⟩]⟩,
    ⟨⟨.up,0,2⟩,[⟨1/2,1⟩]⟩,
    ⟨⟨.up,1/2,2⟩,[⟨1/2,1⟩]⟩,
    ⟨⟨.up,1/2,2⟩,[⟨1,1⟩]⟩,
    ⟨⟨.up,1/2,2⟩,[⟨0,1/2⟩]⟩,
    ⟨⟨.down,-1,-2⟩,[⟨-1,1⟩]⟩] }

def scenarios :=
  [recovery, recovery.mirror "safeable_descending_recovery", closeRecovery, diveThenClimb]

def run (args : List String) : IO Unit := do
  let output ← match args with
    | [] => pure none
    | ["--output", dir] => pure (some (System.FilePath.mk dir))
    | _ => throw (IO.userError "usage: [--output DIR]")
  if let some dir := output then IO.FS.createDirAll dir
  for s in scenarios do
    match exportSimulation s.name s.parameters s.initial s.advisory s.rounds with
    | none => throw (IO.userError s!"{s.name}: Q rejected the supplied rounds")
    | some json =>
      if let some dir := output then
        IO.FS.writeFile (dir / s!"{s.name}.segments.json") (json.pretty ++ "\n")
      IO.println s!"{s.name}: {s.rounds.length} accepted rounds"

end ACASX.Extra.Safeable.Simulation

def main (args : List String) : IO Unit := ACASX.Extra.Safeable.Simulation.run args
