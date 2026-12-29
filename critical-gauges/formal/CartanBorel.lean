import ReductiveLaw
import MeasurableAxes

/-! Measurable readings on the return alphabet, including at ties. -/
noncomputable section
open MeasureTheory Measure Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp FlagRecovery.Barrier.Address
open Critical.Shuffle
namespace Critical.Returns

open Critical.Selected Matrix WithLp TopologicalSpace
variable {d : ℕ}

theorem collect_cont (n : ℕ) :
    Continuous fun y : ℕ → Torus d =>
      ((((readWord y n).map Prod.fst).prod : SLg (Fin d)).val,
        ((readWord y n).map Prod.snd).sum) := by
  have c : Continuous (fun v : SLg (Fin d) => v.val) := continuous_induced_dom
  induction n with
  | zero =>
    simp only [readWord,List.ofFn_zero,List.map_nil,List.prod_nil,List.sum_nil]
    exact continuous_const
  | succ n ih =>
    have tail := ih.comp (show Continuous (fun y : ℕ → Torus d => fun i => y (i+1)) from
      continuous_pi fun i => continuous_apply _)
    simp only [read_more,List.map_cons,List.prod_cons,List.sum_cons,SpecialLinearGroup.coe_mul]
    exact ((c.comp (continuous_apply 0).fst).mul tail.fst).prodMk
      ((continuous_apply 0).snd.add tail.snd)

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Op (d : ℕ) := Vec d →L[ℝ] Vec d

private def euclid (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Op d :=
  (LinearMap.toContinuousLinearMap).toLinearMap.comp Matrix.toEuclideanLin.toLinearMap

private theorem inject (g : SLg (Fin d)) : Function.Injective (euclid d g.val) := by
  have inv : (g⁻¹).val * g.val = 1 := by
    rw [← SpecialLinearGroup.coe_mul,inv_mul_cancel,SpecialLinearGroup.coe_one]
  have id (x : Vec d) : euclid d (g⁻¹).val (euclid d g.val x) = x := by
    change toLp 2 ((g⁻¹).val *ᵥ (WithLp.ofLp (toLp 2 (g.val *ᵥ WithLp.ofLp x)))) = x
    simp only [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec,toLp_ofLp]
  exact Function.LeftInverse.injective id

local instance : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
scoped instance : SecondCountableTopology (SLg (Fin d)) :=
  secondCountableTopology_induced _ _ (fun g : SLg (Fin d) => g.val)

variable [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
theorem withCentre_meas (u : Fin d → ℝ) (n : ℕ) :
    Measurable (fun y => withCentre u y n) := by
  letI : MeasurableSpace (Op d) := borel _
  letI : BorelSpace (Op d) := ⟨rfl⟩
  have c := collect_cont (d := d) n
  have m := measurable_axes (((euclid d).continuous_of_finiteDimensional.comp c.fst).measurable)
    (fun _ => inject _) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))
  apply Measurable.add _ c.snd.measurable
  change Measurable (fun y : ℕ → Torus d => ∑ i, u i *
    cartan ((readWord y n).map Prod.fst).prod i)
  apply Finset.measurable_fun_sum
  intro i _
  have h := ((measurable_pi_apply i).comp m).neg
  simp only [Function.comp_def,affineSides,neg_neg] at h
  exact measurable_const.mul h

end Critical.Returns
