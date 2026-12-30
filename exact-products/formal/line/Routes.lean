import CountableLine.Maps
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check the new modules and inspect the project declarations used in their proofs. -/

open Lean
run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  let mut audit : CollectAxioms.State := {}
  let mut count := 0
  let mut decls := 0
  let mut modules := 0
  let targets : List Name := [`CountableLine.ArcLists, `CountableLine.Backward, `CountableLine.Codings, `CountableLine.Compatibility, `CountableLine.Conditional, `CountableLine.Crossings, `CountableLine.Decoding, `CountableLine.Deletion, `CountableLine.Directions, `CountableLine.Displacement, `CountableLine.Exceptional, `CountableLine.Exchange, `CountableLine.Extraction, `CountableLine.Fibres, `CountableLine.FiniteWords, `CountableLine.Focus, `CountableLine.ForwardCost, `CountableLine.Grids, `CountableLine.Jitter, `CountableLine.JointCost, `CountableLine.Labels, `CountableLine.Movement, `CountableLine.Multiplicities, `CountableLine.Observations, `CountableLine.Occupancy, `CountableLine.Partners, `CountableLine.Projection, `CountableLine.RateComparison, `CountableLine.Reduction, `CountableLine.Rescaling, `CountableLine.Rewards, `CountableLine.Savings, `CountableLine.Signal, `CountableLine.Speed, `CountableLine.Stages, `CountableLine.Subsidy, `CountableLine.Survival, `CountableLine.TestPrice, `CountableLine.Trail, `CountableLine.Trials, `CountableLine.Vertices, `CountableLine.Wagers, `CountableLine.Windows, `CountableLine.Inputs, `CountableLine.Independent, `CountableLine.Maps]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let app := targets.contains mod
    if app then modules := modules + 1
    if app then
      for n in data.constNames do
        project := project.insert n
        do
          let some info := env.checked.get.find? n | throwError "missing {n}"
          if info.isUnsafe then throwError "unsafe {n}"
          match info with
          | .axiomInfo _ => throwError "local axiom {n}"
          | .thmInfo _ => count := count + 1
          | _ => pure ()
          let (_, st) := ((CollectAxioms.collect n).run env).run audit
          audit := st
          decls := decls + 1
  unless modules == targets.length do throwError "incomplete module set {modules}"
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  logInfo m!"AUDIT_PASS {modules} modules / {decls} constants / {count} proof constants / {audit.axioms}"
  let routes : List (Name × List Name × List Name) := [
    (`CutOverlaps.History.Junction.IntegrableWords.line,
      [`CutOverlaps.History.Junction.IntegrableWords.no_gap, `CutOverlaps.History.Junction.IntegrableWords.exact, `CutOverlaps.History.Junction.IntegrableWords.entropy_bound, `CutOverlaps.History.Junction.IntegrableWords.speed_limit, `CutOverlaps.History.Junction.Ledger.speed_eq, `CutOverlaps.History.Junction.Panel.supply], []),
    (`CutOverlaps.History.Junction.IntegrableWords.no_gap,
      [`CutOverlaps.History.Junction.line_rotations, `CutOverlaps.History.Junction.Ledger.immobile, `CutOverlaps.History.Junction.IntegrableWords.backward, `CutOverlaps.History.Junction.Ledger.speed_le], []),
    (`CutOverlaps.History.Junction.IntegrableWords.scalar_limit,
      [`CutOverlaps.History.Junction.Ledger.key_rate, `CutOverlaps.History.Junction.IntegrableWords.scalar_price], []),
    (`CutOverlaps.History.Junction.Ledger.speed_eq,
      [`CutOverlaps.History.Junction.IntegrableWords.scalar_limit, `CutOverlaps.History.Junction.Ledger.settle], []),
    (`CutOverlaps.History.Junction.UniformMaps.dimension,
      [`CutOverlaps.History.Junction.binary_names, `CutOverlaps.History.Junction.UniformMaps.contraction, `CutOverlaps.History.Junction.UniformMaps.limit_zero, `CutOverlaps.History.Junction.UniformMaps.coded, `CutOverlaps.History.Junction.UniformMaps.measurable, `CutOverlaps.History.Junction.IntegrableWords.line], []),
    (`CutOverlaps.History.Junction.UniformMaps.iid_dimension,
      [`CutOverlaps.History.Junction.UniformMaps.dimension, `CutOverlaps.History.Junction.UniformMaps.trivial_product, `CutOverlaps.History.Junction.UniformMaps.product_entropy, `CutOverlaps.History.Junction.UniformMaps.product_pair], []),
    (`CutOverlaps.History.Junction.UniformMaps.iid_line,
      [`CutOverlaps.History.Junction.UniformMaps.iid_dimension, `CutOverlaps.History.Junction.UniformMaps.map_entropy, `CutOverlaps.History.Junction.IntegrableWords.line_hull, `CutOverlaps.History.Junction.IntegrableWords.line_reader, `CutOverlaps.History.Junction.IntegrableWords.scalar_limit, `CutOverlaps.History.Junction.Ledger.immobile], []),
    (`CutOverlaps.History.Junction.UniformMaps.line,
      [`CutOverlaps.History.Junction.UniformMaps.dimension, `CutOverlaps.History.Junction.UniformMaps.map_entropy, `CutOverlaps.History.Junction.IntegrableWords.line_hull, `CutOverlaps.History.Junction.IntegrableWords.exact], [])]
  for (goal, required, excluded) in routes do
    let mut seen : NameSet := {}
    let mut stack := [goal]
    while !stack.isEmpty do
      let some n := stack.head? | throwError "empty stack"
      stack := stack.drop 1
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError "unknown constant {n}"
      for dep in c.getUsedConstantsAsSet do
        if project.contains dep && !seen.contains dep then
          stack := dep :: stack
    for n in required do
      unless seen.contains n do throwError "{goal} misses {n}"
    for n in excluded do
      unless project.contains n do throwError "unknown exclusion {n}"
      if seen.contains n then throwError "{goal} uses {n}"
    logInfo m!"ROUTE_PASS {goal} includes {required} excludes {excluded}"
  logInfo m!"PASS {routes.length} routes checked."

#print axioms CutOverlaps.History.Junction.IntegrableWords.line
#print CutOverlaps.History.Junction.Law
#print CutOverlaps.History.Junction.Similarities
#print CutOverlaps.History.Junction.WordCode
#print CutOverlaps.History.Junction.IntegrableWords
#print CutOverlaps.History.Junction.Similarities.agrees
#print CutOverlaps.History.Junction.Similarities.entropy
#print CutOverlaps.History.Junction.Similarities.speed
#check CutOverlaps.History.Junction.IntegrableWords.line
#print axioms CutOverlaps.History.Junction.UniformMaps.line
#check CutOverlaps.History.Junction.UniformMaps.line
#print axioms CutOverlaps.History.Junction.UniformMaps.iid_line
#check CutOverlaps.History.Junction.UniformMaps.iid_line
#print CutOverlaps.History.Junction.SimInput
#print CutOverlaps.History.Junction.UniformMaps.Uniform
#print CutOverlaps.History.Junction.UniformMaps.mapEntropy
#print CutOverlaps.History.Junction.Trip.chi
#print CutOverlaps.Ball.Hausdorff

