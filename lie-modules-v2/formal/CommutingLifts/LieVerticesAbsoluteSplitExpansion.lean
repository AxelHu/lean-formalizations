module
public import CommutingLifts.LieVerticesAbsoluteSplitCoefficients
public import CommutingLifts.LieVerticesAbsoluteSplitExtension

/-!
# Every extended intertwiner is a finite linear combination of original ones
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AbsoluteSplit
noncomputable section

open Finset
open scoped Classical

open Module TensorProduct CycleCount

variable {k K V : Type} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
    {ι : Type} (b : Basis ι k K)

variable {G : Type} [Group G] (ρ : Representation k G V)
    (u : Module.End K (K ⊗[k] V))

def coefficient (i : ι) : Module.End k V :=
  (coeff b i).comp ((u.restrictScalars k).comp (TensorProduct.mk k K V 1))

theorem coefficient_at (i : ι) (v : V) :
    coefficient b u i v = coeff b i (u (1 ⊗ₜ[k] v)) := rfl

theorem coefficient_hom (hu : u ∈ MapLift.hom (baseRep K ρ) (baseRep K ρ)) (i : ι) :
    coefficient b u i ∈ MapLift.hom ρ ρ := by
  intro g x
  rw [coefficient_at,coefficient_at,← coeff_change,← LinearMap.baseChange_tmul]
  exact congrArg (coeff b i) (hu g (1 ⊗ₜ[k] x))

variable [Module.Finite k V]

/-- A single finite support suffices: take the union over a basis of the original module.
The basis of the field extension is allowed to have an infinite index set. -/
theorem finite_sum (hu : u ∈ MapLift.hom (baseRep K ρ) (baseRep K ρ)) :
    ∃ (s : Finset ι) (f : ι → EndG ρ), u = ∑ i ∈ s, b i • extend K ρ (f i) := by
  let v := Free.chooseBasis k V
  choose t ht using fun j => finite_expansion b (u (1 ⊗ₜ[k] v j))
  let s := univ.biUnion t
  let f := fun i => LocalSplit.endMap ρ (coefficient b u i) (coefficient_hom b ρ u hu i)
  refine ⟨s,f,?_⟩
  apply (v.baseChange K).ext
  intro j
  have hj : t j ⊆ s := subset_biUnion_of_mem t (mem_univ j)
  rw [Basis.baseChange_apply,LinearMap.sum_apply]
  simp only [f,LinearMap.smul_apply,extend_intertwiner,LinearMap.baseChange_tmul,
    coefficient_at,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  exact (ht j s hj).symm

end
end CommutingLifts.LieVertices.AbsoluteSplit
