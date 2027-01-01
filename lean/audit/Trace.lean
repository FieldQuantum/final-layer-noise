import Lean

/-!
Standalone reader for check_arxiv.py (29 December, Paper.Seeded).
Run after building Paper and Unconditional. It exports direct references
from loaded declarations, split by statement and body. Use arxiv_full.py
for the 30 December index and audit/Replay.lean for kernel verification.
-/

set_option autoImplicit false
open Lean

private def projectModule (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[i.toNat]!
  guard (#[`Paper, `FinalLayer, `Unconditional, `BandNoiseAudit].any fun p => p.isPrefixOf m)
  return m

private def projectRefs (env : Environment) (e : Expr) : Array String :=
  ((e.getUsedConstants.filter fun n => (projectModule env n).isSome).map
    fun n => n.toString).qsort (· < ·)

private def declarationJSON (name : Name) : MetaM Json := do
  let env ← getEnv
  let some m := projectModule env name | throwError "Not a project declaration: {name}"
  let some decl := env.find? name | throwError "Unknown declaration: {name}"
  if Name.isPrefixOf `Paper.Seeded name && !Name.isPrefixOf `Paper.Seeded m then
    throwError "Expected a Paper.Seeded source module for {name}, found {m}"
  let range ← findDeclarationRanges? name
  let start := range.map (·.selectionRange.pos.line)
  let stop := range.map (·.range.endPos.line)
  let type ← Meta.ppExpr decl.type
  let deps := (decl.value? (allowOpaque := true)).map (projectRefs env) |>.getD #[]
  return Json.mkObj [
    ("name", toJson name.toString), ("module", toJson m.toString),
    ("is_theorem", toJson (match decl with | .thmInfo _ => true | _ => false)),
    ("start", toJson start), ("end", toJson stop),
    ("type", toJson (type.pretty 120)), ("statement_refs", toJson (projectRefs env decl.type)),
    ("body_refs", toJson deps)]

def main (names : List String) : IO Unit := do
  if names.isEmpty then throw <| IO.userError "Expected a fully qualified declaration name"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Paper}, {module := `Unconditional}] {}
  let opts := Options.empty.setBool `pp.fullNames true
  for n in names do
    let (record, _, _) ← (declarationJSON n.toName).toIO
      { fileName := "<audit>", fileMap := default, options := opts } { env := env }
    IO.println record.compress
