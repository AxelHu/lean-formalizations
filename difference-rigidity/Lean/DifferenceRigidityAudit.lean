module
import all PrefixChoice.Windows
import all PrefixChoice.TradeRoute
import all PrefixChoice.TradeReturn
import all PrefixChoice.TradeCounts
import all PrefixChoice.TradeIsland
import all PrefixChoice.TradeResidual
import all PrefixChoice.TradeLanguages
import all PrefixChoice.TradeTelescope
import all PrefixChoice.TradeEliminate
import all PrefixChoice.TradeWalk
import all PrefixChoice.TradeObserve
import all PrefixChoice.RigidChannel
import all PrefixChoice.RigidConnect
import all PrefixChoice.RigidSplit
import all PrefixChoice.RigidFourth
import all PrefixChoice.RigidCross
import all PrefixChoice.RigidAxes
import all PrefixChoice.RigidReadout
import all PrefixChoice.RigidLetter
import all PrefixChoice.RigidReport
import all PrefixChoice.RigidSchedule
import all PrefixChoice.RigidIndependence
import all PrefixChoice.RigidAtoms
import all PrefixChoice.RigidRootLaw
import all PrefixChoice.RigidCovariance
import all PrefixChoice.RigidFibers
import all PrefixChoice.RigidContraction
import all PrefixChoice.RigidGrading
import all PrefixChoice.RigidFiltration
import all PrefixChoice.RigidEuler
import all PrefixChoice.RigidRemainder
import all PrefixChoice.RigidCutoff
import all PrefixChoice.RigidLogarithms
import all DifferenceRigidity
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
    if [`PrefixChoice.Windows, `PrefixChoice.TradeRoute, `PrefixChoice.TradeReturn, `PrefixChoice.TradeCounts, `PrefixChoice.TradeIsland, `PrefixChoice.TradeResidual, `PrefixChoice.TradeLanguages, `PrefixChoice.TradeTelescope, `PrefixChoice.TradeEliminate, `PrefixChoice.TradeWalk, `PrefixChoice.TradeObserve, `PrefixChoice.RigidChannel, `PrefixChoice.RigidConnect, `PrefixChoice.RigidSplit, `PrefixChoice.RigidFourth, `PrefixChoice.RigidCross, `PrefixChoice.RigidAxes, `PrefixChoice.RigidReadout, `PrefixChoice.RigidLetter, `PrefixChoice.RigidReport, `PrefixChoice.RigidSchedule, `PrefixChoice.RigidIndependence, `PrefixChoice.RigidAtoms, `PrefixChoice.RigidRootLaw, `PrefixChoice.RigidCovariance, `PrefixChoice.RigidFibers, `PrefixChoice.RigidContraction, `PrefixChoice.RigidGrading, `PrefixChoice.RigidFiltration, `PrefixChoice.RigidEuler, `PrefixChoice.RigidRemainder, `PrefixChoice.RigidCutoff, `PrefixChoice.RigidLogarithms, `DifferenceRigidity].contains mod then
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
  unless modules == 34 do throwError "unexpected module count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {count} declarations / {proofs} proof constants, {seen.toList}"
