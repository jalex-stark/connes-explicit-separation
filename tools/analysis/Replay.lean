import LeanChecker.Replay
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-!
# Kernel replay of the two games and Appendix B

Run from the repository root after building, in a fresh Lean process.

    lake env lean -j1 -s 65536 --run tools/analysis/Replay.lean

Read the project's object files as data. Start a kernel environment with
Mathlib as its only import. Give the kernel all the project declarations
reachable from the listed theorems, including proofs and constructors.
No project import or elaboration extension is loaded into that environment.
The trust base still includes the installed Lean kernel, the checker itself
and Mathlib with its imports.

An optional additional argument of the form Module=Theorem adds one more
starting module and theorem. The checker requires the full Lean names.
-/
open Lean

namespace ReleaseReplay

def modules : Array Name := #[`Connes.Clip57, `Connes.DoubleGames, `Connes.CarryTrade]

def roots : Array Name := #[
  `MIPStar.Connes.Clip57.separation,
  `MIPStar.Connes.Clip57.commuting,
  `MIPStar.Connes.Clip57.sizes,
  `MIPStar.Connes.Double.First.closed,
  `MIPStar.Connes.Double.First.uniform,
  `MIPStar.Connes.Hinge.Flux.no,
  `MIPStar.Connes.Binary.necessary,
  `MIPStar.Connes.Skew.no,
  `MIPStar.Connes.Carry.no,
  `MIPStar.Connes.Tradeoff.Shard55.closed,
  `MIPStar.Connes.Tradeoff.Single10.closed,
  `MIPStar.Connes.Tradeoff.Single11.closed,
  `MIPStar.Connes.Tradeoff.Single13x8.closed,
  `MIPStar.Connes.Tradeoff.Single14x8.closed,
  `MIPStar.Connes.Tradeoff.Single17x12.closed,
  `MIPStar.Connes.Tradeoff.SingleWing.closed,
  `MIPStar.Connes.Carry.paper,
  `MIPStar.Connes.Carry.other,
  `MIPStar.Connes.Carry.ten,
  `MIPStar.Connes.Carry.eleven,
  `MIPStar.Connes.Carry.thirteen,
  `MIPStar.Connes.Carry.fourteen,
  `MIPStar.Connes.Carry.seventeen,
  `MIPStar.Connes.Carry.singleWing]

def localModule (m : Name) : Bool :=
  [`Connes, `LeanMipstar, `GaoYuZhi, `Support].contains m.getRoot

private def objectData (mod : Name) : IO ModuleData := do
  let base ← findOLean mod
  let mut files := #[base]
  let server := OLeanLevel.server.adjustFileName base
  let full := OLeanLevel.private.adjustFileName base
  if ← server.pathExists then
    files := files.push server
    if ← full.pathExists then files := files.push full
  let parts ← readModuleDataParts files
  let some (obj, _) := parts.back? | throw <| IO.userError s!"Empty object {mod}"
  if obj.isModule && files.size != 3 then
    throw <| IO.userError s!"Private module data missing for {mod}"
  return obj

abbrev DeclMap := Std.HashMap Name ConstantInfo

private def readProject (starts : Array Name) : IO DeclMap := do
  let mut seen : NameSet := {}
  let mut pending := starts
  let mut all : DeclMap := {}
  let mut count := 0
  repeat
    let some m := pending.back? | break
    pending := pending.pop
    if seen.contains m then continue
    unless localModule m do throw <| IO.userError s!"Unexpected starting module {m}"
    seen := seen.insert m
    let obj ← objectData m
    count := count + 1
    for imp in obj.imports do
      if localModule imp.module then pending := pending.push imp.module
    for ci in obj.constants do
      let n := ci.name
      if let some old := all[n]? then
        unless ci.type == old.type && ci.value? == old.value? do
          throw <| IO.userError s!"Conflicting declarations for {n} in {m}"
      all := all.insert n ci
  IO.println s!"Read {count} project object files as data"
  return all

private def closure (all : DeclMap) (starts : Array Name) : IO DeclMap := do
  for n in starts do
    let some (.thmInfo _) := all[n]? | throw <| IO.userError s!"Missing theorem {n}"
  let mut pending := starts
  let mut selected : DeclMap := {}
  let mut proofs := 0
  repeat
    let some n := pending.back? | break
    pending := pending.pop
    if selected.contains n then continue
    let some ci := all[n]? | continue
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial declaration {n}"
    if let .axiomInfo _ := ci then throw <| IO.userError s!"Project postulate {n}"
    if let .opaqueInfo _ := ci then throw <| IO.userError s!"Unexpected opaque declaration {n}"
    if let .thmInfo _ := ci then proofs := proofs + 1
    selected := selected.insert n ci
    for d in ci.getUsedConstantsAsSet do
      if all.contains d && !selected.contains d then pending := pending.push d
  IO.println s!"Selected {selected.size} declarations, including {proofs} theorems"
  return selected

def run (extra : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut entries := modules
  let mut targets := roots
  for spec in extra do
    let [m, n] := spec.splitOn "=" | throw <| IO.userError "Expected Module=Theorem"
    entries := entries.push m.toName
    targets := targets.push n.toName
  let selected ← closure (← readProject entries) targets
  IO.println "The initial environment imports only Mathlib"
  (← IO.getStdout).flush
  let initial ← importModules #[{ module := `Mathlib }] {}
  for (n, _) in selected do
    if (initial.toKernelEnv.find? n).isSome then
      throw <| IO.userError s!"Declaration already present in initial environment {n}"
  let checked ← initial.replay' selected
  let deps : CollectAxioms.State :=
    ((targets.forM CollectAxioms.collect).run checked).run {} |>.2
  for (n, ci) in selected do
    let some found := checked.toKernelEnv.find? n
      | throw <| IO.userError s!"Missing after replay {n}"
    unless found.type == ci.type && found.value? == ci.value? do
      throw <| IO.userError s!"Changed type or body {n}"
    unless deps.visited.contains n do throw <| IO.userError s!"Unreached declaration {n}"
  for ax in deps.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected dependency {ax}"
  for n in targets do IO.println s!"Replayed {n}"
  IO.println s!"All {targets.size} theorems verified, combined axioms {deps.axioms}"
  IO.println "Every selected declaration was reached and has unchanged type and body"

end ReleaseReplay

def main (args : List String) : IO Unit := ReleaseReplay.run args
