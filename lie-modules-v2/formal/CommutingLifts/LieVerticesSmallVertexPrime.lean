module

public import CommutingLifts.LieVerticesSmallVertexOrder
public import Mathlib.GroupTheory.Sylow

/-!
# Minimal relative subgroups are p-groups

The index of a Sylow subgroup is invertible on the endomorphism
space. Its transfer therefore contains every invariant projector.
Localization at a vertex supplies an injection into that Sylow
subgroup, without any prior assumption on the vertex.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset
open scoped Classical

open Actual Module MulAction

variable {K G M : Type} [Field K] [Group G] [Fintype G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    {p : ℕ} [Fact p.Prime] [CharP K p]

theorem trace_sylow (S : Sylow p G) (e : invariantRing G (End K M)) :
    Traced S.toSubgroup e := by
  let c := (Fintype.card (G ⧸ S.toSubgroup) : K)
  have hc : c ≠ 0 := by
    apply mt (CharP.cast_eq_zero_iff K p _).mp
    rw [← Nat.card_eq_fintype_card,← Subgroup.index_eq_card]
    exact S.not_dvd_index
  have he (g : G) : g • (c⁻¹ • e.val) = c⁻¹ • e.val := by
    apply LinearMap.ext
    intro x
    rw [conjugate_apply,LinearMap.smul_apply,smul_comm]
    change c⁻¹ • (g • e.val) x = _
    rw [invariant,LinearMap.smul_apply]
  refine ⟨⟨c⁻¹ • e.val,fun g => he g.val⟩,?_⟩
  apply Subtype.ext
  change ∑ q : G ⧸ S.toSubgroup, rep q • (c⁻¹ • e.val) = e.val
  simp only [he,sum_const,card_univ]
  rw [← Nat.cast_smul_eq_nsmul K,smul_inv_smul₀ hc]

theorem vertex_p_group (p : ℕ) [Fact p.Prime] [CharP K p]
    {e : invariantRing G (End K M)} (he : IsIdempotentElem e)
    {P : Subgroup G} (hp : AtVertex P e) : IsPGroup p P := by
  let S := Classical.arbitrary (Sylow p G)
  obtain ⟨q,hq⟩ : ∃ q : G ⧸ S.toSubgroup, q ∈ fixedPoints P (G ⧸ S.toSubgroup) := by
    by_contra! h
    exact hp.nonzero he (killed_transfer _ h (trace_sylow S e))
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  have hm (x : P) : g⁻¹ * x.val * g ∈ S.toSubgroup := by
    rw [mul_assoc]
    exact QuotientGroup.eq.mp (hq x).symm
  let f : P →* S.toSubgroup :=
    { toFun := fun x => ⟨_,hm x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
  exact S.isPGroup.of_injective f (fun x y h =>
    Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h))))

end
end CommutingLifts.LieVertices.Small
