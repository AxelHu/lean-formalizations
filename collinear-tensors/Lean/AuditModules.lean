import Lean
import TriplePrice

/-!
Check the axiom closure of constants in the imported module data, including
auxiliary declarations. This complements the human-readable list in AuditAll.
This file is an audit command, not an input to the proof library.
-/
open Lean

set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  let mut theorems := 0
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`TriplePrice).isPrefixOf mod do continue
    let mut count := 0
    let mut proofs := 0
    for name in data.constNames do
      let some ci := env.find? name | throwError "unresolved {name} in {mod}"
      if let .axiomInfo _ := ci then throwError "local axiom {name} in {mod}"
      if let .thmInfo _ := ci then proofs := proofs + 1
      for a in ← collectAxioms name do
        unless permitted.contains a do
          throwError "forbidden axiom {a} in {name} from {mod}"
      count := count + 1
    if mod != `TriplePrice then
      if count == 0 then throwError "empty module data for {mod}"
      modules := modules + 1
    total := total + count
    theorems := theorems + proofs
    IO.println s!"{mod} {count} {proofs}"
  if modules == 0 then throwError "TriplePrice library not found"
  IO.println s!"OK {modules} proof modules, {total} constants, {theorems} theorem constants"
