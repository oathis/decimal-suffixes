import Lean.Replay

/-!
Second pass over the regular project declarations. A separate process
loads only the external Lean and Mathlib dependencies as the starting
environment, then submits project constants to Lean's kernel replay.
This uses the same Lean kernel as the elaborator.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let targets := args.map String.toName
  let mut imports : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for m in targets do
    let file ← findOLean m
    let data ← readModuleDataParts #[file]
    let some (mod,_) := data[0]? | throw <| IO.userError s!"Empty module {m}"
    if mod.isModule then throw <| IO.userError s!"Unsupported split module {m}"
    for entry in mod.imports do
      if !targets.contains entry.module && !imports.any (·.module == entry.module) then
        imports := imports.push entry
    for ci in mod.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom {ci.name}"
      if !ci.isUnsafe && !ci.isPartial then
        cs := cs.insert ci.name ci
  let base ← importModules imports {}
  for m in targets do
    if base.header.moduleNames.contains m then
      throw <| IO.userError s!"Unexpected project import {m}"
  let result ← base.toKernelEnv.replay cs
  for (n, _) in cs.toList do
    if (result.find? n).isNone then throw <| IO.userError s!"Missing result {n}"
  IO.println s!"REPLAY PASS {targets.length} modules, {cs.size} constants"
