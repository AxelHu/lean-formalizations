module
import all PrefixChoice.Windows
import all PrefixChoice.CommonBox
import all PrefixChoice.WindowBound
import all PrefixChoice.ExtraLeaves
import all PrefixChoice.Surplus
import all PrefixChoice.Screen
import all PrefixChoice.FifthLetter
import all PrefixChoice.WindowPairs
import all PrefixChoice.ForbiddenLadder
import all PrefixChoice.ResetGroups
import all PrefixChoice.PairPacking
import all PrefixChoice.FiveLists
import all PrefixChoice.PaneChart
import all PrefixChoice.PaneRows
import all PrefixChoice.PaneRead
import all PrefixChoice.PaneStock
import all PrefixChoice.PanePacket
import all PrefixChoice.PaneAssemble
import all PrefixChoice.PaneAcquire
import all PrefixChoice.PaneExtract
import all PrefixChoice.PaneClock
import all PrefixChoice.PaneRenumber
import all PrefixChoice.PaneGuard
import all PrefixChoice.PanePaid
import all PrefixChoice.PaneSound
import all PrefixChoice.PanePeak
import all PrefixChoice.PaneDuo
import all PrefixChoice.PaneTriple
import all PrefixChoice.PaneInterior
import all PrefixChoice.PaneDye
import all PrefixChoice.PaneTint
import all PrefixChoice.PaneBands
import all PrefixChoice.PaneReady
import all PrefixChoice.PaneStair
import all PrefixChoice.PaneMerge
import all PrefixChoice.PaneProfile
import all PrefixChoice.PaneEdge
import all PrefixChoice.PaneGreedy
import all PrefixChoice.PaneDeck
import all PrefixChoice.PaneSingle
import all PrefixChoice.PaneCapacity
import all PrefixChoice.PaneDistinct
import all PrefixChoice.PaneFill
import all PrefixChoice.PaneThreshold
import all PrefixChoice.PaneRepaint
import all PrefixChoice.PaneAmplify
import all PrefixChoice.PaneGuardWord
import all PrefixChoice.PaneGrid
import all PrefixChoice.PaneAddress
import all PrefixChoice.PaneLabels
import all PrefixChoice.PaneLocal
import all PrefixChoice.PaneOrder
import all PrefixChoice.PaneEvents
import all PrefixChoice.PaneRound
import all PrefixChoice.PaneCode
import all PrefixChoice.PaneDouble
import all PrefixChoice.PaneSizes
import all PrefixChoice.PaneCost
import all PrefixChoice.PaneSupply
import all PrefixChoice.PaneIterate
import all PrefixChoice.PaneLinear
import all PrefixChoice.PaneMinimum
import all PrefixChoice.PaneComparison
import all PrefixChoice.PaneLineage
import all PrefixChoice.PaneHistory
import all PrefixChoice.PaneResidues
import all PrefixChoice.PaneUniversal
import all WindowTables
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
    if [`PrefixChoice.Windows, `PrefixChoice.CommonBox, `PrefixChoice.WindowBound, `PrefixChoice.ExtraLeaves, `PrefixChoice.Surplus, `PrefixChoice.Screen, `PrefixChoice.FifthLetter, `PrefixChoice.WindowPairs, `PrefixChoice.ForbiddenLadder, `PrefixChoice.ResetGroups, `PrefixChoice.PairPacking, `PrefixChoice.FiveLists, `PrefixChoice.PaneChart, `PrefixChoice.PaneRows, `PrefixChoice.PaneRead, `PrefixChoice.PaneStock, `PrefixChoice.PanePacket, `PrefixChoice.PaneAssemble, `PrefixChoice.PaneAcquire, `PrefixChoice.PaneExtract, `PrefixChoice.PaneClock, `PrefixChoice.PaneRenumber, `PrefixChoice.PaneGuard, `PrefixChoice.PanePaid, `PrefixChoice.PaneSound, `PrefixChoice.PanePeak, `PrefixChoice.PaneDuo, `PrefixChoice.PaneTriple, `PrefixChoice.PaneInterior, `PrefixChoice.PaneDye, `PrefixChoice.PaneTint, `PrefixChoice.PaneBands, `PrefixChoice.PaneReady, `PrefixChoice.PaneStair, `PrefixChoice.PaneMerge, `PrefixChoice.PaneProfile, `PrefixChoice.PaneEdge, `PrefixChoice.PaneGreedy, `PrefixChoice.PaneDeck, `PrefixChoice.PaneSingle, `PrefixChoice.PaneCapacity, `PrefixChoice.PaneDistinct, `PrefixChoice.PaneFill, `PrefixChoice.PaneThreshold, `PrefixChoice.PaneRepaint, `PrefixChoice.PaneAmplify, `PrefixChoice.PaneGuardWord, `PrefixChoice.PaneGrid, `PrefixChoice.PaneAddress, `PrefixChoice.PaneLabels, `PrefixChoice.PaneLocal, `PrefixChoice.PaneOrder, `PrefixChoice.PaneEvents, `PrefixChoice.PaneRound, `PrefixChoice.PaneCode, `PrefixChoice.PaneDouble, `PrefixChoice.PaneSizes, `PrefixChoice.PaneCost, `PrefixChoice.PaneSupply, `PrefixChoice.PaneIterate, `PrefixChoice.PaneLinear, `PrefixChoice.PaneMinimum, `PrefixChoice.PaneComparison, `PrefixChoice.PaneLineage, `PrefixChoice.PaneHistory, `PrefixChoice.PaneResidues, `PrefixChoice.PaneUniversal, `WindowTables].contains mod then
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
  unless modules == 68 do throwError "unexpected module count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {count} declarations / {proofs} proof constants, {seen.toList}"
