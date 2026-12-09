import Lean

/-!
# Implicit arguments with a default value stay hidden

`Plant S C` stands for `Plant S C Unit (S → S)`, and `TriggeredModel plant` for
`TriggeredModel plant Unit`: these type parameters have default values. Lean gives the
projections of such a structure the parameter as an implicit argument with a default
(`{K : optParam Type Unit}`), and its pretty-printer shows an argument that equals its default
unless it is the last one, implicit or not. A goal would read `p.dynamics Unit (S → S) k c` and
`(m.toHybridModel Unit).controller`. This delaborator marks those arguments as skipped, so they
are hidden like every other implicit argument: `p.dynamics k c` and `m.controller`.
-/

namespace CPSLib

open Lean PrettyPrinter Delaborator SubExpr

/-- Hide the implicit arguments with a default value of an application of a constant, then print it
as usual. Fails, leaving the application to the other delaborators, where there are none. -/
@[delab app]
def delabHideImplicitDefaults : Delab := do
  let e ← getExpr
  let .const c _ := e.getAppFn | failure
  let some info := (← getEnv).find? c | failure
  let numArgs := e.getAppNumArgs
  let mut hidden : Array Nat := #[]
  let mut type := info.type
  for i in [:numArgs] do
    let .forallE _ domain body binderInfo := type | break
    if !binderInfo.isExplicit && domain.isOptParam then hidden := hidden.push i
    type := body
  if hidden.isEmpty then failure
  let pos ← getPos
  let options := hidden.foldl (init := (← read).optionsPerPos) fun options i =>
    let argPos := pos.pushNaryArg numArgs i
    options.insert argPos ((options.getD argPos {}).setBool `pp.analysis.skip true)
  withReader (fun ctx => { ctx with optionsPerPos := options }) delabApp

end CPSLib
