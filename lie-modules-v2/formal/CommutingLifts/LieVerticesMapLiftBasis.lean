module

public import CommutingLifts.LieVerticesMapLiftBasic

/-!
# The image of every integral basis is a field basis
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

open Submodule

variable {A V W K ι : Type} [AddCommGroup A] [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : A →ₗ[ℤ] V} (hf : Extension K f)

include hf in
theorem map_ext {u v : V →ₗ[K] W} (h : ∀ x, u (f x) = v (f x)) : u = v := by
  apply LinearMap.ext
  intro z
  have hz := hf.spans (show z ∈ (⊤ : Submodule K V) from mem_top)
  induction hz using span_induction with
  | mem y hy => obtain ⟨x,rfl⟩ := hy; exact h x
  | zero => rw [map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul r x _ hx => rw [map_smul,map_smul,hx]

variable [Fintype ι] (b : Basis ι ℤ A)

def basis : Basis ι K V := by
  refine Basis.mk (independent hf b) ?_
  refine hf.spans.trans (span_le.mpr ?_)
  rintro _ ⟨x,rfl⟩
  let T := span K (Set.range fun i => f (b i))
  rw [← b.sum_repr x,map_sum]
  apply T.sum_mem
  intro i _
  rw [map_zsmul,← Int.cast_smul_eq_zsmul K]
  exact T.smul_mem _ (subset_span ⟨i,rfl⟩)

@[simp] theorem basis_apply (i : ι) : basis hf b i = f (b i) := by
  simp [basis,Basis.mk_apply]

theorem of_basis (b' : Basis ι K V) (h : ∀ i, f (b i) = b' i) : Extension K f where
  spans := by
    rw [← b'.span_eq]
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,h i⟩
  size := (finrank_eq_card_basis b).trans (finrank_eq_card_basis b').symm

end
end CommutingLifts.LieVertices.MapLift
