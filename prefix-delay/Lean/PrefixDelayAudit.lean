module
import all PrefixChoice.Minor
import all PrefixChoice.Precision
import all PrefixChoice.Mark
import all PrefixChoice.Coin
import all PrefixChoice.Budget
import all PrefixChoice.Common
import all PrefixChoice.Contract
import all PrefixChoice.Certificate
import all PrefixChoice.Remove
import all PrefixChoice.Pairs
import all PrefixChoice.Window
import all PrefixChoice.Arithmetic
import all PrefixChoice.Halving
import all PrefixChoice.Factor
import all PrefixChoice.FactorialPrice
import all PrefixDelay
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# Check all declarations in the declared libraries

The Lean 4.37 public axiom collector uses the per-module dependency
records from elaboration. The accompanying leanchecker invocation also
replays the modules. Neither check substitutes for reading the statements.
-/
open Lean

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`PrefixChoice.Minor, `PrefixChoice.Precision, `PrefixChoice.Mark, `PrefixChoice.Coin, `PrefixChoice.Budget, `PrefixChoice.Common, `PrefixChoice.Contract, `PrefixChoice.Certificate, `PrefixChoice.Remove, `PrefixChoice.Pairs, `PrefixChoice.Window, `PrefixChoice.Arithmetic, `PrefixChoice.Halving, `PrefixChoice.Factor, `PrefixChoice.FactorialPrice, `PrefixDelay].contains mod then
      let mut n : Nat := 0
      let mut r : Nat := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then
          throwError "unsafe declaration {name}"
        else if ci.isPartial then
          let .str parent "_unsafe_rec" := name | throwError "partial declaration {name}"
          let some (.defnInfo body) := env.checked.get.find? parent |
            throwError "missing definition for {name}"
          unless body.safety == .safe do throwError "non-total definition {parent}"
        else
          for dep in ci.getUsedConstantsAsSet do
            let some target := env.checked.get.find? dep | throwError "missing {dep}"
            if target.isUnsafe || target.isPartial then
              throwError "{name} uses a non-kernel implementation {dep}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => r := r+1
        | _ => pure ()
        for ax in ← collectAxioms name do
          unless [`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {name}"
          seen := seen.insert ax
        n := n+1
      logInfo m!"module: {mod} constants: {n} proof constants: {r}"
      modules := modules+1
      count := count+n
      proofs := proofs+r
  unless modules == 16 do throwError "unexpected module count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {count} declarations / {proofs} proof constants, {seen.toList}"
