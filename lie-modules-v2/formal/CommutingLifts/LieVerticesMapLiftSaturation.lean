module

public import CommutingLifts.LieVerticesMapLiftRational

/-!
# A saturated sublattice keeps its rank in every scalar extension
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

open Submodule

variable {A V K : Type} [AddCommGroup A] [Free ℤ A] [Module.Finite ℤ A]
    [Field K] [AddCommGroup V] [Module K V]
    {L : Submodule ℤ A} {S : Submodule K V} {f : A →ₗ[ℤ] V}
    (hf : Extension K f) (hl : Saturated L) (h : ∀ x, x ∈ L → f x ∈ S)

include hf hl in
/-- The field span inside any indicated target has precisely the integral
rank, since a saturated lattice contains each of its ambient Smith vectors. -/
theorem rank_span :
    finrank K (span K (Set.range (inside f h))) = finrank ℤ L := by
  let := finite hf
  obtain ⟨r,s⟩ := L.smithNormalForm (Free.chooseBasis ℤ A)
  let W := span K (Set.range (inside f h))
  let z (i : Fin r) : L := ⟨s.bM (s.f i),saturated_iff.mp hl _ _ (Smith.nonzero s i)
    ((s.snf i) ▸ (s.bN i).property)⟩
  let w (i : Fin r) : W := ⟨inside f h (z i),subset_span ⟨z i,rfl⟩⟩
  have hw : LinearIndependent K w := by
    apply LinearIndependent.of_comp (S.subtype.comp W.subtype)
    exact (independent hf s.bM).comp s.f s.f.injective
  apply le_antisymm
  · let g : L →ₗ[ℤ] W :=
      (inside f h).codRestrict (W.restrictScalars ℤ) (fun x => subset_span ⟨x,rfl⟩)
    apply rank_upper g
    intro y _
    let T := span K (Set.range g)
    have he : W ≤ T.map W.subtype := by
      apply span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact ⟨g x,subset_span ⟨x,rfl⟩,rfl⟩
    obtain ⟨u,hu,huy⟩ := he y.property
    exact (Subtype.ext huy : u = y) ▸ hu
  · rw [finrank_eq_card_basis s.bN]
    exact hw.fintype_card_le_finrank

include hf hl in
theorem inside_extension (hd : finrank K S ≤ finrank ℤ L) : Extension K (inside f h) := by
  let := finite hf
  have hr := rank_span hf hl h
  have he : span K (Set.range (inside f h)) = ⊤ :=
    Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,hr]; exact hd)
  exact ⟨he.ge,(hr.symm.trans (by rw [he,finrank_top]))⟩

end
end CommutingLifts.LieVertices.MapLift
