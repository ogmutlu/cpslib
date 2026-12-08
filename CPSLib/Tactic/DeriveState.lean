import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic.FunProp
import CPSLib.Stdlib.State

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
quantified ODEs, the topology) comes from the instances in `CPSLib.Stdlib.State`.

Supported: structures without parameters and without parents, whose field types do not depend
on other fields.
-/

namespace CPSLib.DeriveState

open Lean Elab Command Meta

/-- What the generated code needs to know about a structure state. -/
private structure StateInfo where
  ctor : Name
  fields : Array Name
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
  let fields := structInfo.fieldNames
  if fields.isEmpty then
    throwError "deriving ODEState: `{declName}` has no fields"
  withLocalDeclD `s (mkConst declName) fun s => do
    let types ← fields.mapM fun field => do
      if (isSubobjectField? env declName field).isSome then
        throwError "deriving ODEState: `{declName}` extends another structure; not supported"
      let type ← inferType (← mkProjection s field)
      if type.containsFVar s.fvarId! then
        throwError "deriving ODEState: the type of field `{field}` depends on another field"
      return type
    let tuple ← types.pop.foldrM (fun t acc => mkAppM ``Prod #[t, acc]) types.back!
    let topology ← trySynthInstance (← mkAppM ``TopologicalSpace #[tuple])
    let hasTopology := topology matches .some _
    let tupleType ← withOptions (·.setBool `pp.fullNames true) <| PrettyPrinter.delab tuple
    return { ctor := (getStructureCtor env declName).name, fields, tupleType, hasTopology }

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
  let projections ← info.fields.mapM fun field => `($(mkCIdent (declName ++ field)) $s)
  let tuple ← projections.pop.foldrM (fun x acc => `(($x, $acc))) projections.back!
  let components ← (List.range info.fields.size).toArray.mapM
    (tupleComponent info ``Prod.fst ``Prod.snd p)
  elabCommand (← `(command|
    instance : CPSLib.ODEState $S $(info.tupleType) where
      toFields := fun $s => $tuple
      ofFields := fun $p => $(mkCIdent info.ctor) $components*
      ofFields_toFields _ := rfl))
  if info.hasTopology then
    for h : i in [:info.fields.size] do
      let field := info.fields[i]
      let proof ← tupleComponent info ``Continuous.fst ``Continuous.snd
        (← `(continuous_induced_dom (f := (CPSLib.ODEState.toFields : $S → _)))) i
      let name := mkIdent (`_root_ ++ declName ++ Name.mkSimple s!"continuous_{field}")
      elabCommand (← `(command|
        @[fun_prop] theorem $name : Continuous $(mkCIdent (declName ++ field)) := $proof))

initialize
  registerDerivingHandler ``CPSLib.ODEState fun declNames => do
    declNames.forM deriveODEState
    return true

end CPSLib.DeriveState
