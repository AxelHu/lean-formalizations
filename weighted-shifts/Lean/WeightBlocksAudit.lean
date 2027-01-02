module
import all WeightBlocks.Triads
import all WeightBlocks.PrefixGain
import all WeightBlocks.Spread
import all WeightBlocks.Phase
import all WeightBlocks.Sequence
import all WeightBlocks.Cheap
import all WeightBlocks.Local
import all WeightBlocks.Groups
import all WeightBlocks.Move
import all WeightBlocks.SparseChoice
import all WeightBlocks.JointRounding
import all WeightBlocks.Sampling
import all WeightBlocks.Adaptive
import all WeightBlocks.Tail
import all WeightBlocks.Chernoff
import all WeightBlocks.Reserve
import all WeightBlocks.Schedules
import all WeightBlocks.Blocks
import all WeightBlocks.Kernels
import all WeightBlocks.Assembly
import all WeightBlocks.Law
import all WeightBlocks.Frostman
import all WeightBlocks.Support
import all WeightBlocks.Alphabet
import all WeightBlocks.Counting
import all WeightBlocks.Threshold
import all WeightBlocks.Deadline
import all WeightBlocks.Moments
import all WeightBlocks.Missing
import all WeightBlocks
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
    if [`WeightBlocks.Triads, `WeightBlocks.PrefixGain, `WeightBlocks.Spread, `WeightBlocks.Phase, `WeightBlocks.Sequence, `WeightBlocks.Cheap, `WeightBlocks.Local, `WeightBlocks.Groups, `WeightBlocks.Move, `WeightBlocks.SparseChoice, `WeightBlocks.JointRounding, `WeightBlocks.Sampling, `WeightBlocks.Adaptive, `WeightBlocks.Tail, `WeightBlocks.Chernoff, `WeightBlocks.Reserve, `WeightBlocks.Schedules, `WeightBlocks.Blocks, `WeightBlocks.Kernels, `WeightBlocks.Assembly, `WeightBlocks.Law, `WeightBlocks.Frostman, `WeightBlocks.Support, `WeightBlocks.Alphabet, `WeightBlocks.Counting, `WeightBlocks.Threshold, `WeightBlocks.Deadline, `WeightBlocks.Moments, `WeightBlocks.Missing, `WeightBlocks].contains mod then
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
  unless modules == 30 do throwError "unexpected module count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {count} declarations / {proofs} proof constants, {seen.toList}"
