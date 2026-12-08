import Lean

/-!
# The source of the hybrid program, for `#show_hp`

`attribute [show_hp_template] d` keeps the source text of the definition `d`, so that `#show_hp`
prints the loop of `HybridModel.program` from the program as it is written rather than from a
copy. Elaborated, the `do` block of the program is a chain of `forIn`s over tuples, which does not
print back as the loop it was written as. The attribute is added after the definition, not as
`@[show_hp_template]`: the source range of a definition is recorded only once it is elaborated.
-/

namespace CPSLib

open Lean

/-- The source text of every definition marked `show_hp_template`. -/
initialize showHPTemplateExt : SimplePersistentEnvExtension (Name × String) (NameMap String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun map (name, text) => map.insert name text
    addImportedFn := fun modules =>
      modules.foldl (fun map entries =>
        entries.foldl (fun map (name, text) => map.insert name text) map) {} }

initialize registerBuiltinAttribute {
  name := `show_hp_template
  descr := "keep the source text of a definition, for `#show_hp`"
  add := fun decl _ kind => do
    unless kind matches .global do throwError "`show_hp_template` must be global"
    let some ranges ← findDeclarationRanges? decl
      | throwError "no source text for `{decl}` yet: add the attribute after the definition, \
          with `attribute [show_hp_template] {decl}`"
    let fileMap ← getFileMap
    let text := String.Pos.Raw.extract fileMap.source (fileMap.ofPosition ranges.range.pos)
      (fileMap.ofPosition ranges.range.endPos)
    modifyEnv (showHPTemplateExt.addEntry · (decl, text)) }

/-- The source text of a definition marked `show_hp_template`. -/
def showHPTemplate? (env : Environment) (decl : Name) : Option String :=
  (showHPTemplateExt.getState env).find? decl

end CPSLib
