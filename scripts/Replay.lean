import Lean.CoreM
import Lean.Replay

open Lean

/-- Read the full, private declarations, including locally used helpers. -/
def readData (m : Name) : IO ModuleData := do
  let f ← findOLean m
  let mut paths := #[f]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName f
    if ← part.pathExists then paths := paths.push part
  let parts ← readModuleDataParts paths
  if h : 0 < parts.size then return parts[parts.size-1].1
  else throw (IO.userError s!"No module data for {m}")

/-- Check all project modules over the same imported library environment.
The built-in replay function checks proofs and recomputes inductive declarations. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := args.map String.toName
  if names.isEmpty then throw (IO.userError "Pass all local modules in import order")
  let mut files := #[]
  let mut external := #[]
  let mut seen : NameSet := {}
  for m in names do
    let file ← readData m
    files := files.push (m,file)
    for i in file.imports do
      if names.contains i.module then
        unless seen.contains i.module do
          throw (IO.userError s!"{m}: replay {i.module} first")
      else if !seen.contains i.module then
        external := external.push ({module := i.module} : Import)
        seen := seen.insert i.module
    seen := seen.insert m
  let env ← importModules external {}
  for m in names do
    if (env.getModuleIdx? m).isSome then throw (IO.userError s!"Already imported {m}")
  let mut kernel := env.toKernelEnv
  for (m,file) in files do
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for c in file.constants do
      if let .axiomInfo _ := c then throw (IO.userError s!"Unexpected local axiom {c.name}")
      batch := batch.insert c.name c
    IO.println s!"Checking {m} ({file.constants.size} constants)"
    (← IO.getStdout).flush
    kernel ← kernel.replay batch
  IO.println s!"Kernel replay succeeded for {files.size} modules."
