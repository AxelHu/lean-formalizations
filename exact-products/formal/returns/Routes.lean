import ReturnPlane.Dimension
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
  let targets : List Name := [`ReturnPlane.Renewal, `ReturnPlane.Names, `ReturnPlane.Waiting, `ReturnPlane.Clock, `ReturnPlane.Collapse, `ReturnPlane.RankOne, `ReturnPlane.Words, `ReturnPlane.Time, `ReturnPlane.Dimension]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let app := targets.contains mod
    if mod.getRoot == `CountableLine then
      for n in data.constNames do project := project.insert n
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
    (`CutOverlaps.History.Junction.ReturnPlane.AffineReturn.dimension,
      [`CutOverlaps.History.Junction.ReturnPlane.AffineReturn.minimal_one, `CutOverlaps.History.Junction.ReturnPlane.AffineReturn.comparison, `CutOverlaps.History.Junction.ReturnPlane.Printed.cost_rate, `CutOverlaps.History.Junction.ReturnPlane.Other.printed_law, `CutOverlaps.History.Junction.ReturnPlane.Other.printed_mean, `CutOverlaps.History.Junction.ReturnPlane.AffineReturn.deficit_increasing, `CutOverlaps.History.Junction.ReturnPlane.Blocks.clock, `CutOverlaps.History.Junction.ReturnPlane.Blocks.original_infinite, `CutOverlaps.History.Junction.UniformMaps.iid_line], [`CutOverlaps.History.Junction.ReturnPlane.minimal_zero]),
    (`CutOverlaps.History.Junction.ReturnPlane.AffineReturn.minimal_one,
      [`CutOverlaps.History.Junction.ReturnPlane.AffineReturn.rank_one, `CutOverlaps.History.Junction.ReturnPlane.Other.block, `CutOverlaps.History.Junction.ReturnPlane.iterate_stationary, `CutOverlaps.History.Junction.ReturnPlane.rescale, `CutOverlaps.History.Junction.ReturnPlane.reletter, `CutOverlaps.History.Junction.ReturnPlane.entropy_limit, `CutOverlaps.History.Junction.ReturnPlane.AffineReturn.all_live], []),
    (`CutOverlaps.History.Junction.ReturnPlane.AffineReturn.rank_one,
      [`CutOverlaps.History.Junction.ReturnPlane.AffineReturn.present, `CutOverlaps.History.Junction.ReturnPlane.Blocks.original, `CutOverlaps.History.Junction.ReturnPlane.Blocks.original_infinite, `CutOverlaps.History.Junction.ReturnPlane.AffineReturn.down_diff], []),
    (`CutOverlaps.History.Junction.ReturnPlane.Blocks.original,
      [`CutOverlaps.History.Junction.ReturnPlane.renewal, `CutOverlaps.History.Junction.ReturnPlane.Blocks.rate_nats, `CutOverlaps.History.Junction.ReturnPlane.Blocks.spelling, `CutOverlaps.History.Junction.ReturnPlane.transfer, `CutOverlaps.History.Junction.ReturnPlane.law_eq, `CutOverlaps.History.Junction.UniformMaps.iid_line], [`CutOverlaps.History.Junction.ReturnPlane.Blocks.original_infinite]),
    (`CutOverlaps.History.Junction.ReturnPlane.renewal,
      [`CutOverlaps.History.Junction.ReturnPlane.expand, `CutOverlaps.History.Junction.ReturnPlane.transfer, `CutOverlaps.History.Junction.ReturnPlane.Blocks.entropy, `CutOverlaps.History.Junction.ReturnPlane.identify, `CutOverlaps.History.Junction.UniformMaps.iid_line], []),
    (`CutOverlaps.History.Junction.ReturnPlane.Blocks.clock,
      [`CutOverlaps.History.Junction.ReturnPlane.decode, `CutOverlaps.History.Junction.ReturnPlane.Blocks.raw_preserving, `CutOverlaps.History.Junction.ReturnPlane.Blocks.burden, `CutOverlaps.History.Junction.ReturnPlane.Blocks.square_moment, `CutOverlaps.History.Junction.ReturnPlane.Blocks.trailing, `CutOverlaps.History.Junction.ReturnPlane.Blocks.edge, `CutOverlaps.History.Junction.ReturnPlane.convert_both, `CutOverlaps.History.Junction.ReturnPlane.triple_price], []),
    (`CutOverlaps.History.Junction.ReturnPlane.Blocks.original_infinite,
      [`CutOverlaps.History.Junction.ReturnPlane.iid_infinite, `CutOverlaps.History.Junction.ReturnPlane.transfer, `CutOverlaps.History.Junction.ReturnPlane.law_eq, `CutOverlaps.History.Junction.ReturnPlane.collapse, `CutOverlaps.History.Junction.ReturnPlane.escape], [`CutOverlaps.History.Junction.UniformMaps.iid_line]),
    (`CutOverlaps.History.Junction.ReturnPlane.AffineReturn.comparison,
      [`CutOverlaps.History.Junction.ReturnPlane.AffineReturn.compare, `CutOverlaps.History.Junction.ReturnPlane.AffineReturn.packed, `CutOverlaps.History.Junction.ReturnPlane.scaled_emit, `CutOverlaps.History.Junction.ReturnPlane.through_marker, `CutOverlaps.History.Junction.ReturnPlane.AffineReturn.present], []),
    (`CutOverlaps.History.Junction.ReturnPlane.Printed.cost_rate,
      [`CutOverlaps.History.Junction.ReturnPlane.BetweenReturns.recover, `CutOverlaps.History.Junction.ReturnPlane.BetweenReturns.recover_infinite, `CutOverlaps.History.Junction.ReturnPlane.Windows.test, `CutOverlaps.History.Junction.ReturnPlane.bill_average, `CutOverlaps.History.Junction.ReturnPlane.bill_infinite], []),
    (`CutOverlaps.History.Junction.ReturnPlane.minimal_zero,
      [`CutOverlaps.History.Junction.ReturnPlane.atomic, `CutOverlaps.History.Junction.ReturnPlane.Blocks.absorbing_code, `CutOverlaps.History.Junction.ReturnPlane.Blocks.absorbing_rate, `CutOverlaps.History.Junction.ReturnPlane.rescale], [`CutOverlaps.History.Junction.UniformMaps.iid_line, `CutOverlaps.History.Junction.ReturnPlane.AffineReturn.present]),
    (`CutOverlaps.History.Junction.ReturnPlane.terminal,
      [`CutOverlaps.History.Junction.ReturnPlane.signed_escape, `CutOverlaps.History.Junction.ReturnPlane.returns_zero, `CutOverlaps.History.Junction.ReturnPlane.steps, `CutOverlaps.History.Junction.ReturnPlane.visit, `CutOverlaps.History.Junction.ReturnPlane.cheap_words], [`CutOverlaps.History.Junction.UniformMaps.iid_line])]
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

#print axioms CutOverlaps.History.Junction.ReturnPlane.AffineReturn.dimension
#check CutOverlaps.History.Junction.ReturnPlane.AffineReturn.dimension
#print axioms CutOverlaps.History.Junction.ReturnPlane.AffineReturn.minimal_one
#check CutOverlaps.History.Junction.ReturnPlane.AffineReturn.minimal_one
#print axioms CutOverlaps.History.Junction.ReturnPlane.minimal_zero
#check CutOverlaps.History.Junction.ReturnPlane.minimal_zero
#print axioms CutOverlaps.History.Junction.ReturnPlane.Blocks.clock
#check CutOverlaps.History.Junction.ReturnPlane.Blocks.clock
#print axioms CutOverlaps.History.Junction.ReturnPlane.terminal
#check CutOverlaps.History.Junction.ReturnPlane.terminal
#print CutOverlaps.History.Junction.ReturnPlane.positionEntropy
#print CutOverlaps.History.Junction.ReturnPlane.draw
#print CutOverlaps.History.Junction.ReturnPlane.AffineReturn.word
#print CutOverlaps.History.Junction.ReturnPlane.AffineReturn.speed
#print CutOverlaps.History.Junction.ReturnPlane.AffineReturn.expense
#print CutOverlaps.History.Junction.ReturnPlane.Blocks.radius
#print CutOverlaps.Ball.Hausdorff
