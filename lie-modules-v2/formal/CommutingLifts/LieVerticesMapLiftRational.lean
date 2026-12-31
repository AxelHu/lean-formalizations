module

public import CommutingLifts.LieVerticesMapLiftMaps

/-!
# Bounding the rank of a rational subspace by clearing denominators
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

open Submodule

variable {A V K : Type} [AddCommGroup A] [Field K] [AddCommGroup V] [Module K V]

def inside (f : A →ₗ[ℤ] V) {L : Submodule ℤ A} {S : Submodule K V}
    (h : ∀ x, x ∈ L → f x ∈ S) : L →ₗ[ℤ] S :=
  (f.comp L.subtype).codRestrict (S.restrictScalars ℤ) (fun x => h x.val x.property)

theorem inside_apply (f : A →ₗ[ℤ] V) {L : Submodule ℤ A} {S : Submodule K V}
    (h : ∀ x, x ∈ L → f x ∈ S) (x : L) : (inside f h x).val = f x.val := rfl

theorem rank_upper [Free ℤ A] [Module.Finite ℤ A] (f : A →ₗ[ℤ] V)
    (h : ⊤ ≤ span K (Set.range f)) : finrank K V ≤ finrank ℤ A := by
  let b := Free.chooseBasis ℤ A
  rw [finrank_eq_card_basis b]
  apply finrank_le_of_span_eq_top (v := fun i => f (b i))
  refine top_unique (h.trans (span_le.mpr ?_))
  rintro _ ⟨x,rfl⟩
  let T := span K (Set.range fun i => f (b i))
  rw [← b.sum_repr x,map_sum]
  apply T.sum_mem
  intro i _
  rw [map_zsmul,← Int.cast_smul_eq_zsmul K]
  exact T.smul_mem _ (subset_span ⟨i,rfl⟩)

variable [Free ℤ A] [Module.Finite ℤ A]
    {L : Submodule ℤ A} [Module ℚ V] {q : A →ₗ[ℤ] V} {T : Submodule ℚ V}

theorem rational_rank (hq : Extension ℚ q) (h : ∀ x, x ∈ L ↔ q x ∈ T) :
    finrank ℚ T ≤ finrank ℤ L := by
  let v := inside q (fun x => (h x).mp)
  apply rank_upper v
  intro y _
  obtain ⟨k,hk,x,hx⟩ := clear hq y.val
  have hxL : x ∈ L := (h x).mpr (hx.symm ▸ (T.restrictScalars ℤ).smul_mem k y.property)
  apply (Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ) |>.mpr hk)).mp
  exact subset_span ⟨⟨x,hxL⟩,Subtype.ext (hx.trans (Int.cast_smul_eq_zsmul ℚ _ _).symm)⟩

end
end CommutingLifts.LieVertices.MapLift
