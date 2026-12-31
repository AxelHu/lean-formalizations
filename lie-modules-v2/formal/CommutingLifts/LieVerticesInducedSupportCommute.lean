module

public import CommutingLifts.LieVerticesInducedSupportExtend

/-!
# The support cut commutes with the induced projection
-/

@[expose] public section

namespace CommutingLifts.LieVertices.InducedCorner
noncomputable section

open Module Actual
open scoped TensorProduct
open scoped Classical

namespace Data

variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    (A : Data K P H S D T)
    {N : Subgroup G} (h : H ≤ N)

theorem embed_cut (F : indSpace K H A.tensorRep.asModule) :
    A.embed (cut K A.tensorRep.asModule h F) = cut K S (A.le.trans h) (A.embed F) := by
  apply Subtype.ext
  funext g
  rw [A.embed_apply, cut_apply, A.embed_apply, value, value, cut_apply]
  split
  · rfl
  · rw [map_zero, map_zero]

variable [Fintype D] [DecidableEq D]

/-- Every right translation in the sum preserves each left coset of N. -/
theorem proj_cut (f : indSpace K P S) :
    A.proj (cut K S (A.le.trans h) f) = cut K S (A.le.trans h) (A.proj f) := by
  apply Subtype.ext
  funext g
  rw [A.proj_apply, cut_apply, A.proj_apply]
  by_cases hg : g ∈ N
  · rw [ite_eq_left hg]
    apply Finset.sum_congr rfl
    intro d _
    rw [cut_apply, ite_eq_left (N.mul_mem hg (h (A.l d).property))]
  · rw [ite_eq_right hg]
    apply Finset.sum_eq_zero
    intro d _
    have hm := mt (N.mul_mem_cancel_right (h (A.l d).property)).mp hg
    rw [cut_apply, ite_eq_right hm, map_zero, smul_zero]

theorem commute_cut : Commute A.proj (cut K S (A.le.trans h)) :=
  LinearMap.ext (A.proj_cut h)

theorem descend_cut (f : indSpace K P S) :
    A.descend (cut K S (A.le.trans h) f) = cut K A.tensorRep.asModule h (A.descend f) := by
  apply A.embed_injective
  rw [A.embed_cut]
  exact A.proj_cut h f

/-- Projection onto the part of the induced summand supported on N. -/
def localProj : Module.End K (indSpace K P S) := A.proj * cut K S (A.le.trans h)

theorem localProj_apply (f : indSpace K P S) :
    A.localProj h f = cut K S (A.le.trans h) (A.proj f) :=
  A.proj_cut h f

theorem localProj_shift (z : N) (f : indSpace K P S) :
    A.localProj h (shift z.val f) = shift z.val (A.localProj h f) := by
  rw [A.localProj_apply, A.proj_shift, cut_shift, A.localProj_apply]

theorem localProj_idempotent : IsIdempotentElem (A.localProj h) := by
  apply LinearMap.ext
  intro f
  change A.localProj h (A.localProj h f) = A.localProj h f
  rw [A.localProj_apply, A.localProj_apply, A.proj_cut h, A.proj_proj, cut_cut]

end Data

end
end CommutingLifts.LieVertices.InducedCorner
