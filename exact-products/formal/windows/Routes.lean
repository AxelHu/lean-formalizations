import IndependentLetters
import RenewalKernel
import DistantWindow
import ImagePacking
import ImageSeparation
import HiddenTranslations
import ConditionalHoles
import Guessing
import CubeCoding
import CubePrecision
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
  let targets : List Name := [`IndependentLetters, `RenewalKernel, `DistantWindow, `ImagePacking, `ImageSeparation, `HiddenTranslations, `ConditionalHoles, `Guessing, `CubeCoding, `CubePrecision]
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
    (`RenewalWindow.Steps.closed_window,
     [`RenewalWindow.Steps.hit_le, `RenewalWindow.Steps.enlarge, `RenewalWindow.Steps.half_open, `RenewalWindow.Steps.restart, `RenewalWindow.Steps.convolution, `RenewalWindow.split_first, `RenewalWindow.Equation.window, `RenewalWindow.Equation.finite_if_visible, `RenewalWindow.Equation.previous, `RenewalWindow.Equation.paid], []),
    (`RenewalWindow.Common.translations,
     [`RenewalWindow.Common.finite_on, `RenewalWindow.Common.pack, `RenewalWindow.Common.separated_pieces, `RenewalWindow.Common.test, `RenewalWindow.Common.shift_chart, `RenewalWindow.Common.shift_separate], []),
    (`RenewalWindow.Common.countable,
     [`RenewalWindow.Common.shared_pos, `RenewalWindow.Common.finite_shared, `RenewalWindow.Common.local_finite, `RenewalWindow.Common.Chart.exclude, `RenewalWindow.Common.discard], []),
    (`RenewalWindow.Common.Images.countable,
     [`RenewalWindow.Common.Images.finite, `RenewalWindow.Common.fixed_target, `RenewalWindow.Common.exceptional, `RenewalWindow.Common.thick_bound, `RenewalWindow.Common.shared_test], [`RenewalWindow.Common.Chart.exclude]),
    (`RenewalWindow.Cube.rational,
     [`RenewalWindow.Cube.hidden_iff, `RenewalWindow.Cube.as_grid, `RenewalWindow.Cube.difference, `RenewalWindow.Cube.snoc], []),
    (`RenewalWindow.Branch.no_graph,
     [`RenewalWindow.Branch.missed, `RenewalWindow.Branch.prefix_lower, `RenewalWindow.Branch.zero, `RenewalWindow.Branch.short_approx, `RenewalWindow.Branch.on_cylinders, `RenewalWindow.split_first], []),
    (`RenewalWindow.Branch.Observation.guess,
     [`RenewalWindow.Branch.Observation.decay, `RenewalWindow.Branch.Observation.Narrow.merge, `RenewalWindow.Branch.discount, `RenewalWindow.Branch.deficit, `RenewalWindow.split_first], []),
    (`RenewalWindow.Cube.graph_null,
     [`RenewalWindow.Cube.lattice_decay, `RenewalWindow.Cube.padded_pair, `RenewalWindow.Cube.point_meas, `RenewalWindow.Cube.point_put, `RenewalWindow.Cube.evaluate, `RenewalWindow.Branch.Observation.guess], [`RenewalWindow.Cube.Heavy]),
    (`RenewalWindow.Cube.two_sided,
     [`RenewalWindow.Cube.heavy_at_factor, `RenewalWindow.Cube.heavy_step, `RenewalWindow.Cube.low_step, `RenewalWindow.Cube.heavy_lower, `RenewalWindow.Cube.block_tail, `RenewalWindow.Cube.Fine.pair, `RenewalWindow.Cube.remove_shift, `RenewalWindow.Branch.discount], []),
    (`RenewalWindow.Cube.SquareLaw.concrete,
     [`RenewalWindow.Cube.SquareLaw.law_tail, `RenewalWindow.Cube.SquareLaw.letter, `RenewalWindow.Cube.SquareLaw.total, `RenewalWindow.Cube.two_sided, `RenewalWindow.Cube.graph_null, `RenewalWindow.Cube.square, `RenewalWindow.Cube.rational], [])]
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

#check RenewalWindow.Equation.finite_if_visible
#check RenewalWindow.Steps.closed_window
#check RenewalWindow.Common.translations
#check RenewalWindow.Common.countable
#check RenewalWindow.Common.Images.countable
#check RenewalWindow.Common.fixed_target
#check RenewalWindow.Branch.no_graph
#check RenewalWindow.Branch.Observation.guess
#check RenewalWindow.Cube.evaluate
#check RenewalWindow.Cube.hidden_iff
#check RenewalWindow.Cube.rational
#check RenewalWindow.Cube.graph_null
#check RenewalWindow.Cube.lattice_decay
#check RenewalWindow.Cube.two_sided
#check RenewalWindow.Cube.SquareLaw.letter
#check RenewalWindow.Cube.SquareLaw.concrete
#print RenewalWindow.Steps
#print RenewalWindow.Common.Gaps
#print RenewalWindow.Common.shared
#print RenewalWindow.Common.Separate
#print RenewalWindow.Common.Images
#print RenewalWindow.Branch.Observation
#print RenewalWindow.Branch.Observation.Witnesses
#print RenewalWindow.Cube.level
#print RenewalWindow.Cube.point
#print RenewalWindow.Cube.lattice
#print RenewalWindow.Cube.Letter
#print RenewalWindow.Cube.Fine
#print RenewalWindow.Cube.Heavy
#print RenewalWindow.Cube.SquareLaw.law
#print axioms RenewalWindow.Cube.SquareLaw.concrete
