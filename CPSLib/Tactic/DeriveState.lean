import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic.FunProp
import CPSLib.Core.State

/-!
# `deriving ODEState`

For a structure whose fields are states,

```lean
structure Ball where
  x : ℝ
  v : ℝ
  deriving ODEState
```

writes

```lean
instance : ODEState Ball (ℝ × ℝ) where
  toFields s := (s.x, s.v)
  ofFields p := ⟨p.1, p.2⟩
  ofFields_toFields _ := rfl
@[fun_prop] theorem Ball.continuous_x : Continuous Ball.x
@[fun_prop] theorem Ball.continuous_v : Continuous Ball.v
```

The continuity lemmas are written only when the fields have a topology. Everything else (ODEs,
quantified ODEs, the topology) comes from the instances in `CPSLib.Core.State`.

A structure may extend states that derive `ODEState` themselves. Its fields are then those of its
parents, followed by its own, and for each parent a continuity lemma of its projection is written,
from which `fun_prop` gets the parent's fields:

```lean
structure ClockedBall extends Ball where
  clock : ℝ
  deriving ODEState
```

writes an instance on `ℝ × ℝ × ℝ` with `toFields s := (s.x, s.v, s.clock)`,
`ClockedBall.continuous_toBall` and `ClockedBall.continuous_clock`.

Supported: structures without parameters, whose field types do not depend on other fields.
-/

namespace CPSLib.DeriveState

open Lean Elab Command Meta

/-- What the generated code needs to know about a structure state. -/
private structure StateInfo where
  /-- All fields, those of the parents first. -/
  fields : Array Name
  /-- The fields the structure declares itself. -/
  ownFields : Array Name
  /-- The parents: the name of the projection to each, and its structure. -/
  parents : Array (Name × Name)
  /-- `T₁ × … × Tₙ`, the tuple of field types. -/
  tupleType : Term
  /-- Whether the tuple of field types has a topology. -/
  hasTopology : Bool

private def stateInfo (declName : Name) : CommandElabM StateInfo := liftTermElabM do
  let env ← getEnv
  let some structInfo := getStructureInfo? env declName
    | throwError "deriving ODEState: `{declName}` is not a structure"
  let indVal ← getConstInfoInduct declName
  unless indVal.numParams == 0 && indVal.levelParams.isEmpty do
    throwError "deriving ODEState: `{declName}` has parameters, which are not supported"
  let fields := getStructureFieldsFlattened env declName (includeSubobjectFields := false)
  if fields.isEmpty then
    throwError "deriving ODEState: `{declName}` has no fields"
  let mut ownFields := #[]
  let mut parents := #[]
  for field in structInfo.fieldNames do
    match isSubobjectField? env declName field with
    | some parent => parents := parents.push (field, parent)
    | none => ownFields := ownFields.push field
  withLocalDeclD `s (mkConst declName) fun s => do
    let types ← fields.mapM fun field => do
      let type ← inferType (← mkProjection s field)
      if type.containsFVar s.fvarId! then
        throwError "deriving ODEState: the type of field `{field}` depends on another field"
      return type
    let tuple ← types.pop.foldrM (fun t acc => mkAppM ``Prod #[t, acc]) types.back!
    let topology ← trySynthInstance (← mkAppM ``TopologicalSpace #[tuple])
    let hasTopology := topology matches .some _
    let tupleType ← withOptions (·.setBool `pp.fullNames true) <| PrettyPrinter.delab tuple
    return { fields, ownFields, parents, tupleType, hasTopology }

/-- Field `i` of the tuple `(f₀, (f₁, …))`: `i` second projections and, unless it is the last
field, one first projection. `fst` and `snd` are `Prod.fst` and `Prod.snd` for a tuple, and
`Continuous.fst` and `Continuous.snd` for a proof that the tuple is continuous. -/
private def tupleComponent (info : StateInfo) (fst snd : Name) (tuple : Term) (i : Nat) :
    CommandElabM Term := do
  let mut component := tuple
  for _ in [:i] do
    component ← `($(mkCIdent snd) $component)
  if i < info.fields.size - 1 then
    component ← `($(mkCIdent fst) $component)
  return component

def deriveODEState (declName : Name) : CommandElabM Unit := do
  let info ← stateInfo declName
  let S := mkCIdent declName
  let s := mkIdent `s
  let p := mkIdent `p
  let fieldIds := info.fields.map mkIdent
  let projections := info.fields.map fun field => mkIdent (`s ++ field)
  let tuple ← projections.pop.foldrM (fun x acc => `(($x, $acc))) projections.back!
  let components ← (List.range info.fields.size).toArray.mapM
    (tupleComponent info ``Prod.fst ``Prod.snd p)
  elabCommand (← `(command|
    instance : CPSLib.ODEState $S $(info.tupleType) where
      toFields := fun $s => $tuple
      ofFields := fun $p => { $[$fieldIds:ident := $components],* }
      ofFields_toFields _ := rfl))
  if info.hasTopology then
    let toFields ← `((CPSLib.ODEState.toFields : $S → $(info.tupleType)))
    let continuousField (i : Nat) : CommandElabM Term := do
      tupleComponent info ``Continuous.fst ``Continuous.snd
        (← `(continuous_induced_dom (f := $toFields))) i
    for field in info.ownFields do
      let some i := info.fields.idxOf? field | continue
      let name := mkIdent (`_root_ ++ declName ++ Name.mkSimple s!"continuous_{field}")
      elabCommand (← `(command|
        @[fun_prop] theorem $name : Continuous $(mkCIdent (declName ++ field)) :=
          $(← continuousField i)))
    -- A parent's topology is induced by its tuple of fields, a part of this one.
    for (projection, parent) in info.parents do
      let parentFields := getStructureFieldsFlattened (← getEnv) parent
        (includeSubobjectFields := false)
      let parts ← parentFields.filterMapM fun field =>
        (info.fields.idxOf? field).mapM continuousField
      let some last := parts.back? | continue
      let proof ← parts.pop.foldrM (fun x acc => `(Continuous.prodMk $x $acc)) last
      let name := mkIdent (`_root_ ++ declName ++ Name.mkSimple s!"continuous_{projection}")
      elabCommand (← `(command|
        @[fun_prop] theorem $name : Continuous $(mkCIdent (declName ++ projection)) :=
          continuous_induced_rng.2 $proof))

initialize
  registerDerivingHandler ``CPSLib.ODEState fun declNames => do
    declNames.forM deriveODEState
    return true

end CPSLib.DeriveState
