import DynamicallySuboptimal
import Lean.Elab.Command

/-!
# Transitive Import Audit

Fails compilation if `Mathlib` or `Mathlib.Tactic` appears anywhere in the
transitive imports of `DynamicallySuboptimal` (which covers
`DynamicallySuboptimal.Abstract` and all transitively imported internal proof
modules).
-/

open Lean Elab Command

run_cmd do
  let modules := (← getEnv).allImportedModuleNames
  let found := #[`Mathlib, `Mathlib.Tactic].filter modules.contains
  unless found.isEmpty do
    throwError "Forbidden umbrella import(s) in the transitive import graph: {found}"
  logInfo m!"Import audit passed: no `Mathlib` or `Mathlib.Tactic` among all {modules.size} imported modules."
