import CPSLib.Core.QODE

/-!
# States with named fields

A continuous state can be a structure instead of a tuple, so that its components have names:

```lean
structure Ball where
  x : ℝ
  v : ℝ
  deriving ODEState
```

`ODEState S F` says that `S` is the tuple `F` of its fields, up to renaming: `toFields` and
`ofFields` convert between the two. Everything a state needs is then read through the tuple, by the
instances below:

- ODEs on `S`, autonomous (`S → S`) or time-dependent (`ℝ → S → S`), are the ODEs on the
  tuple obtained by converting in and out (`Evolvable.induced`).
- A quantified ODE on `S` differentiates the tuple (`IndexedDeriv.induced`).
- The topology, for event regions, is the one of the tuple (`TopologicalSpace.induced`).

Each applies exactly when the tuple has the corresponding instance, so a ball with `x v : ℝ` gets
ODEs and a lane with `x v : Car → ℝ` gets quantified ODEs.

`deriving ODEState` (in `CPSLib.Tactic.DeriveState`) writes the `ODEState` instance and one
continuity lemma per field for `fun_prop`. Then a structure state works with `evolve`,
`ode_deriv`, `event_closed` and `controller_total` exactly as the tuple of its fields would.
-/

namespace CPSLib

/-- A state that ODEs evolve, with named fields: a structure `S` that is the tuple `F` of its
fields, up to renaming. `F` is determined by `S`. -/
class ODEState (S : Type) (F : outParam Type) where
  toFields : S → F
  ofFields : F → S
  ofFields_toFields : ∀ s, ofFields (toFields s) = s

/--
An ODE of kind `β` on `S`, read through `f : S → P` as the ODE `conj ode` on `P`: a trajectory in
`S` follows `ode` when its image under `f` follows `conj ode`. For a structure state, `f` is the
tuple of fields and `conj` converts the vector field: `fun ode p => f (ode (g p))` for an
autonomous ODE, with `g` the inverse of `f`.
-/
abbrev Evolvable.induced {α β S P : Type} [Evolvable α P] (conj : β → α) (f : S → P) :
    Evolvable β S where
  denotation ode trajectory interval :=
    Evolvable.denotation (conj ode) (fun τ => f (trajectory τ)) interval
  rest_closed ode trajectory _ _ hSubset hEvolution :=
    Evolvable.rest_closed (conj ode) (fun τ => f (trajectory τ)) hSubset hEvolution
  zero_duration ode st := Evolvable.zero_duration (conj ode) (f st)

/--
Differentiation through a map `f : S → F` into a state type that already has it, as
`TopologicalSpace.induced` does for topologies: a trajectory in `S` has the derivative `rhs` when
its image under `f` has the derivative `f rhs`. For a structure state, `f` is the tuple of fields,
so a quantified ODE differentiates field by field, exactly as the tuple would be.
-/
abbrev IndexedDeriv.induced {I S F : Type} [IndexedDeriv I F] (f : S → F) : IndexedDeriv I S where
  has_deriv indices trajectory rhs interval t :=
    IndexedDeriv.has_deriv indices (fun τ => f (trajectory τ)) (f rhs) interval t
  mono indices trajectory rhs t _ _ h :=
    IndexedDeriv.mono indices (fun τ => f (trajectory τ)) (f rhs) t h
  zero_duration indices st rhs := IndexedDeriv.zero_duration indices (f st) (f rhs)

namespace ODEState

variable {S F : Type} [ODEState S F]

/-- An autonomous ODE on a state is the ODE on the tuple of its fields. -/
instance evolvable [Evolvable (F → F) F] : Evolvable (S → S) S :=
  Evolvable.induced (fun ode p => toFields (ode (ofFields p))) (toFields : S → F)

/-- A time-dependent ODE on a state is the ODE on the tuple of its fields. -/
instance evolvableTime [Evolvable (ℝ → F → F) F] : Evolvable (ℝ → S → S) S :=
  Evolvable.induced (fun ode t p => toFields (ode t (ofFields p))) (toFields : S → F)

/-- A quantified ODE on a state differentiates the tuple of its fields. -/
instance indexedDeriv {I : Type} [IndexedDeriv I F] : IndexedDeriv I S :=
  IndexedDeriv.induced (toFields : S → F)

/-- The topology of a state is the one of the tuple of its fields. -/
instance topologicalSpace [TopologicalSpace F] : TopologicalSpace S :=
  TopologicalSpace.induced (toFields : S → F) inferInstance

end ODEState

end CPSLib
