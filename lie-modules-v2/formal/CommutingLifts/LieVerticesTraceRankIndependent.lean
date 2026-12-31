module

public import CommutingLifts.LieVerticesMarksLaw

/-!
# Independent image vectors selected by orthogonal idempotents
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

variable {K M ι : Type} [Field K] [AddCommGroup M] [Module K M] [Fintype ι]

/-- Extract one independent vector from each selected summand, using
only idempotence and orthogonality in the ambient vector space. -/
theorem independent_of_images (f : ι → End K M)
    (he : ∀ i, f i * f i = f i) (ho : ∀ i j, i ≠ j → f i * f j = 0)
    (x : ι → M) (hn : ∀ i, x i ≠ 0) (hx : ∀ i, x i ∈ (f i).range) :
    LinearIndependent K x := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  have hw (j : ι) : f i (x j) = if j = i then x i else 0 := by
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl]
      obtain ⟨y,hy⟩ := hx i
      rw [←hy,←mul_apply_eq_comp,he]
    rw [ite_eq_right h]
    obtain ⟨y,hy⟩ := hx j
    rw [←hy,←mul_apply_eq_comp,ho i j (Ne.symm h)]
    rfl
  have hz := congrArg (f i) hc
  rw [map_sum,map_zero] at hz
  simp only [map_smul,hw,smul_ite,smul_zero,sum_ite_eq',mem_univ,ite_true] at hz
  exact (smul_eq_zero.mp hz).resolve_right (hn i)

end
end CommutingLifts.LieVertices.TraceRank
