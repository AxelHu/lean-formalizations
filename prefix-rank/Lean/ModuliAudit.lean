module
import all RowWindows.Hyperplane
import all CantorModuli
import all CantorModuli.Record
import all CantorModuli.Sparse
import all CantorModuli.Separation
import all CantorModuli.Local
import all CantorModuli.Band
import all CantorModuli.Concave
import all CantorModuli.Optimal
import all CantorModuli.Moments
import all CantorModuli.Survival
import all CantorModuli.Traversal
import all CantorModuli.BandCost
import all CantorModuli.Composition
import all CantorModuli.Prepaid
import all CantorModuli.Weighted
import all CantorModuli.Forest
import all CantorModuli.Price
import all CantorModuli.Slots
import all CantorModuli.Arbitrary
import all CantorModuli.Pivots
import all CantorModuli.Rank
import all CantorModuli.Bill
import all CantorModuli.Pruned
import all CantorModuli.Restriction
import all CantorModuli.Tokens
import all CantorModuli.Feasible
import all CantorModuli.Averages
import all CantorModuli.Generation
import all CantorModuli.AllLevels
import all CantorModuli.ExactRank
import all CantorModuli.Full
import all CantorModuli.Cycle
import all CantorModuli.Heat
import all CantorModuli.Curvature
import all CantorModuli.Tolls
import all CantorModuli.Subadditive
import all CantorModuli.Shift
import all CantorModuli.Restart
import all CantorModuli.Horizon
import all CantorModuli.Crossover
import all CantorModuli.Powers
import all CantorModuli.Avoid
import all CantorModuli.Rounding
import all CantorModuli.Trim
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
    if (`CantorModuli).isPrefixOf mod || mod == `RowWindows.Hyperplane then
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
  unless modules == 45 do throwError "unexpected module count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {count} declarations / {proofs} proof constants, {seen.toList}"
