module
public import CommutingLifts.LieVerticesCycleCountBase

/-!
# Extracting coefficients for an extension of arbitrary degree
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AbsoluteSplit
noncomputable section

open Finset
open scoped Classical

open Module TensorProduct CycleCount

variable {k K V : Type} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
    {ι : Type} (b : Basis ι k K)

def coeff (i : ι) : K ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap.comp (TensorProduct.map (b.coord i) LinearMap.id)

theorem coeff_pure (i : ι) (c : K) (v : V) :
    coeff b i (c ⊗ₜ[k] v) = b.repr c i • v := by
  rw [coeff,LinearMap.comp_apply,TensorProduct.map_tmul,LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul,Basis.coord_apply]
  rfl

theorem coeff_change (i : ι) (u : Module.End k V) (z : K ⊗[k] V) :
    coeff b i (u.baseChange K z) = u (coeff b i z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c v => rw [LinearMap.baseChange_tmul,coeff_pure,coeff_pure,map_smul]

/-- On any larger finite index set the same coefficient sum still reconstructs the tensor. -/
theorem finite_expansion (z : K ⊗[k] V) :
    ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t → ∑ i ∈ t, b i ⊗ₜ[k] coeff b i z = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨u,hu⟩ := hy
    refine ⟨s ∪ u,fun t ht => ?_⟩
    simp only [map_add,TensorProduct.tmul_add,sum_add_distrib,
      hs t (subset_union_left.trans ht),hu t (subset_union_right.trans ht)]
  | tmul c v =>
    refine ⟨(b.repr c).support,fun t ht => ?_⟩
    have hc := b.linearCombination_repr c
    rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ ht (fun i a => a • b i)
      (fun _ _ => zero_smul _ _)] at hc
    simp only [coeff_pure,← TensorProduct.smul_tmul,← TensorProduct.sum_tmul,hc]

end
end CommutingLifts.LieVertices.AbsoluteSplit
