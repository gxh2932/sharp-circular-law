import LeanChecker.Replay
import Lean

/-!
Replay declarations from this package over the pinned mathlib environment.
Run after scripts/verify.sh. Only the listed entry files and their project
dependencies are loaded. Mathlib itself is supplied as a compiled dependency.
-/
open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base : Array Import := #[{module := `Mathlib}]
  Lean.withImportModules base {} fun env => do
    let mut modules := #[`CircularLaw, `SharpStatement, `PlainModel, `Comparison,
        `BernoulliAudit, `CaptureAudit]
    for entry in (← System.FilePath.readDir "CircularLaw") do
      if entry.path.extension == some "lean" then
        modules := modules.push ((Name.mkSimple "CircularLaw").str (entry.fileName.dropEnd 5).toString)
    unless modules.size == 1135 do
      throw (IO.userError "Unexpected number of modules")
    let mut additions : Std.HashMap Name ConstantInfo := {}
    for m in modules do
      let f ← findOLean m
      let parts ← readModuleDataParts #[f]
      let some (d, _) := parts[0]? | throw (IO.userError s!"Missing data for {m}")
      for ci in d.constants do
        additions := additions.insert ci.name ci
    let mut count := 0
    for (_, ci) in additions do
      if !ci.isUnsafe && !ci.isPartial then count := count + 1
    IO.println s!"Replaying {count} declarations from {modules.size} modules over Mathlib"
    unless additions.contains `SharpStatement.sharp && additions.contains `Comparison.sharp &&
        additions.contains `CircularLaw.sublinear_nullity &&
        additions.contains `SharpStatement.sublinear_nullity &&
        additions.contains `Comparison.sublinear_nullity do
      throw (IO.userError "Incomplete declaration set")
    let checked ← env.replay' additions
    for (nm, ci) in additions do
      if !ci.isUnsafe && !ci.isPartial then
        unless (checked.toKernelEnv.find? nm).isSome do throw (IO.userError s!"Missing {nm}")
    IO.println "Project replay passed."
