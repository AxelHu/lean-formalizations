import Lean

/- Auxiliary reader for the compiled files. No declaration in the
   mathematical development imports this program. -/

open Lean

def projectModule (env : Environment) (name : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? name
  let home := env.header.moduleNames[idx.toNat]!
  guard ((`CommutingLifts).isPrefixOf home || (`DotLie39).isPrefixOf home ||
    (`LieModulesV2).isPrefixOf home)
  return home

def directUses (info : ConstantInfo) : Array Name := Id.run do
  let mut acc := info.type.getUsedConstants
  if let some body := info.value? true then
    acc := acc ++ body.getUsedConstants
  if let .inductInfo item := info then
    acc := acc ++ item.ctors.toArray
  return acc

def report (env : Environment) (root : Name) : IO Unit := do
  if (env.find? root).isNone then throw (IO.userError s!"unknown declaration {root}")
  let mut todo := [root]
  let mut seen : Std.HashSet Name := {}
  let mut modules : Std.HashSet Name := {}
  while !todo.isEmpty do
    let here := todo.head!
    todo := todo.tail!
    if seen.contains here then continue
    let some home := projectModule env here | continue
    seen := seen.insert here
    modules := modules.insert home
    let some info := env.find? here | throw (IO.userError s!"missing declaration {here}")
    for dep in directUses info do
      if !seen.contains dep then todo := dep :: todo
  IO.println s!"{root}  constants {seen.size}  project modules {modules.size}"
  for m in modules.toArray.qsort Name.lt do
    IO.println s!"  {m}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `CommutingLifts}, {module := `DotLie39},
    {module := `LieModulesV2}] {}
  if args == ["--owners"] then
    let input ← IO.getStdin
    repeat
      let line ← input.getLine
      if line.isEmpty then break
      let name := line.trimAscii.toString.toName
      let some home := projectModule env name | throw (IO.userError s!"unknown project declaration {name}")
      IO.println s!"{name}\t{home}"
    return
  if args.isEmpty then throw (IO.userError "give at least one complete declaration name")
  for name in args do
    report env name.toName
