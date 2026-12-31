module

public import CommutingLifts.LieVerticesPolytabloidColumns

/-!
# Paired ranks on a quotient without any basis hypothesis
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset
open scoped Matrix
open scoped Classical

variable {K R M X I : Type} [Field K] [Ring R] [Algebra K R]
  [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
  [Fintype X] [Fintype I]
  (c : M ≃ₗ[K] (X → K)) {S : Submodule R M} (v : I → S)
  [DecidableEq X] (hv : Submodule.span K (Set.range v) = ⊤)
  (L : Submodule R S) (hL : ∀ u : S, u ∈ L ↔ ∀ y : S, c y.val ⬝ᵥ c u.val = 0)

include hv hL in
/-- Pairing with all the columns detects the image of the action modulo the radical. -/
theorem paired_ker (a : R) :
    ((columns c v)ᵀ * actionMatrix c R a * columns c v).mulVecLin.ker =
      ((Algebra.lsmul K K (S ⧸ L) a).comp
        ((L.mkQ.restrictScalars K).comp (Fintype.linearCombination K v))).ker := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, columns_mulVec, action_mulVec,
    transpose_zero_iff c v hv, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Algebra.lsmul_apply, ← map_smul]
  change _ ↔ Submodule.Quotient.mk (p := L) (a • Fintype.linearCombination K v z) = 0
  rw [Submodule.Quotient.mk_eq_zero, hL]
  rfl

include hv hL in
/-- Rank of the operator on the quotient, even for redundant coordinates. -/
theorem paired_rank (a : R) :
    ((columns c v)ᵀ * actionMatrix c R a * columns c v).rank =
      finrank K (Algebra.lsmul K K (S ⧸ L) a).range := by
  let q := (L.mkQ.restrictScalars K).comp (Fintype.linearCombination K v)
  have hq : q.range = ⊤ := by
    unfold q
    rw [LinearMap.range_comp_of_range_eq_top _
      ((Fintype.range_linearCombination K v).trans hv)]
    exact LinearMap.range_eq_top.mpr L.mkQ_surjective
  let F := Algebra.lsmul K K (S ⧸ L) a
  have hr := ((columns c v)ᵀ * actionMatrix c R a * columns c v).mulVecLin.finrank_range_add_finrank_ker
  rw [paired_ker c v hv L hL a] at hr
  rw [← Matrix.finrank_range_mulVecLin, ← LinearMap.range_comp_of_range_eq_top F hq]
  exact Nat.add_right_cancel (hr.trans (F.comp q).finrank_range_add_finrank_ker.symm)

include hv hL in
theorem gram_rank :
    ((columns c v)ᵀ * columns c v).rank = finrank K (S ⧸ L) := by
  have h := paired_rank c v hv L hL (1 : R)
  rw [map_one, Matrix.mul_one, map_one, LinearMap.finrank_range_of_inj
    (show Function.Injective (1 : End K (S ⧸ L)) from fun _ _ e => e)] at h
  exact h

end
end CommutingLifts.LieVertices.Polytabloid
