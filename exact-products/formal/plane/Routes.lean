import LettersAndProducts
import ProductInformation
import PolynomialClosure
import DiagonalPowers
import ElementaryLimits
import PlaneApplication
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
  let targets : List Name := [`LettersAndProducts, `ProductInformation, `PolynomialClosure, `DiagonalPowers, `ElementaryLimits, `PlaneApplication]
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
    (`PlaneWord.input,
     [`PlaneWord.scaled_eq, `PlaneWord.same_class, `PlaneWord.rescale, `PlaneWord.all_special, `PlaneWord.full, `PlaneWord.projector_id, `PlaneWord.unscale_row, `PlaneWord.row_check, `PlaneWord.has_torus, `PlaneWord.torus, `PlaneWord.inverse_generator, `PlaneWord.inverse_hull, `PlaneWord.class_injective, `PlaneWord.projective_free, `PlaneWord.first, `PlaneWord.mod_five, `PlaneWord.scaled, `PlaneWord.projective_entropy, `PlaneWord.joint, `PlaneWord.rate], [`PlaneWord.caps]),
    (`PlaneWord.dense,
     [`PlaneWord.poly_eval, `PlaneWord.all_special, `PlaneWord.generator, `PlaneWord.unit_det, `PlaneWord.projector_nonzero, `PlaneWord.int_nonzero, `PlaneWord.has_torus, `PlaneWord.distinguish, `PlaneWord.ratios, `PlaneWord.factors, `PlaneWord.cube_clear, `PlaneWord.equal_shift, `PlaneWord.transfer, `PlaneWord.finite_tests], [`PlaneWord.caps, `PlaneWord.rate, `PlaneWord.class_injective]),
    (`PlaneWord.class_injective,
     [`PlaneWord.class_iff, `PlaneWord.projective_free, `PlaneWord.separated, `PlaneWord.positive, `PlaneWord.ratios_of_scalar, `PlaneWord.same_residue, `PlaneWord.clear_product, `PlaneWord.first, `PlaneWord.mod_five, `PlaneWord.keep_first], [`PlaneWord.dense]),
    (`PlaneWord.scaled_eq,
     [`PlaneWord.same_class, `PlaneWord.rescale, `PlaneWord.positive_scale], [`PlaneWord.all_special]),
    (`PlaneWord.projective_entropy,
     [`PlaneWord.joint, `PlaneWord.phi_prod, `PlaneWord.change_variables, `PlaneWord.fibre, `PlaneWord.observed_inj, `PlaneWord.class_injective, `PlaneWord.normalized], [`PlaneWord.dense]),
    (`PlaneWord.full,
     [`PlaneWord.elementary, `PlaneWord.conjugate, `PlaneWord.curve_cont, `PlaneWord.curve_value, `PlaneWord.curve_zero, `PlaneWord.stretch_cancel, `PlaneWord.diag_one, `PlaneWord.diag_value, `PlaneWord.remove_discontinuity], [`PlaneWord.projector_nonzero, `PlaneWord.factors]),
    (`PlaneWord.inverse_hull,
     [`PlaneWord.EntryPoly.factors, `PlaneWord.cancel_pow], [`PlaneWord.full, `PlaneWord.torus]),
    (`PlaneWord.caps,
     [`PlaneWord.input], [])]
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

#check PlaneWord.input
#check PlaneWord.dense
#check PlaneWord.class_iff
#check PlaneWord.projective_free
#check PlaneWord.class_injective
#check PlaneWord.same_class
#check PlaneWord.total_mass
#check PlaneWord.projective_entropy
#check PlaneWord.rate
#check PlaneWord.full
#check PlaneWord.torus
#check PlaneWord.caps
#print PlaneWord.base
#print PlaneWord.letter
#print PlaneWord.unitLetter
#print PlaneWord.unitProduct
#print PlaneWord.semigroup
#print PlaneWord.Hull
#print PlaneWord.phi
#print PlaneWord.binary
#print PlaneWord.law
#print PlaneWord.scaledEntropy
#print axioms PlaneWord.input
