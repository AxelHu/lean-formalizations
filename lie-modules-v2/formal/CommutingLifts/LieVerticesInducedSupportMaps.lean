module

public import CommutingLifts.LieVerticesInducedSupportCommute

/-!
# Splitting the supported summand by restriction and extension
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

/-- The representation on the subgroup of N corresponding to H. -/
abbrev localRep := pullRep h A.tensorRep

abbrev localSpace := indSpace K (H.subgroupOf N) (A.localRep h).asModule

/-- Extend by zero before applying the original embedding. -/
def localUp : A.localSpace h →ₗ[K] indSpace K P S :=
  A.embed.comp (extendN h A.tensorRep)

theorem localUp_shift (z : N) (F : A.localSpace h) :
    A.localUp h (shift z F) = shift z.val (A.localUp h F) := by
  rw [localUp, LinearMap.comp_apply, extendN_shift, A.embed_shift, LinearMap.comp_apply]

variable [Fintype D] [DecidableEq D]

/-- Restrict the tensor-valued function obtained by descent. -/
def localDown : indSpace K P S →ₗ[K] A.localSpace h :=
  (restrictN h A.tensorRep).comp A.descend

theorem localDown_shift (z : N) (f : indSpace K P S) :
    A.localDown h (shift z.val f) = shift z (A.localDown h f) := by
  rw [localDown, LinearMap.comp_apply, A.descend_shift, restrictN_shift, LinearMap.comp_apply]

theorem localDown_localUp (F : A.localSpace h) : A.localDown h (A.localUp h F) = F := by
  rw [localDown, localUp, LinearMap.comp_apply, LinearMap.comp_apply, A.descend_embed,
    restrict_extend]

theorem localUp_localDown (f : indSpace K P S) :
    A.localUp h (A.localDown h f) = A.localProj h f := by
  rw [localDown, localUp, LinearMap.comp_apply, LinearMap.comp_apply, extend_restrict,
    A.embed_cut, A.localProj_apply]
  rfl

theorem localProj_localUp (F : A.localSpace h) :
    A.localProj h (A.localUp h F) = A.localUp h F := by
  rw [← A.localUp_localDown, A.localDown_localUp]

theorem mem_local_range_iff {f : indSpace K P S} :
    f ∈ (A.localProj h).range ↔ A.localProj h f = f := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [← A.localUp_localDown h u, A.localProj_localUp]
  exact fun hf => ⟨f, hf⟩

/-- The image is exactly the supported part of the original image. -/
theorem mem_local_range {f : indSpace K P S} :
    f ∈ (A.localProj h).range ↔ f ∈ A.proj.range ∧ ∀ g ∉ N, f.val g = 0 := by
  rw [A.mem_range_iff, ← cut_fixed_iff K S (A.le.trans h)]
  constructor
  · rintro ⟨u, rfl⟩
    rw [A.localProj_apply, A.proj_cut h, A.proj_proj, cut_cut]
    exact ⟨rfl, rfl⟩
  rintro ⟨h₁, h₂⟩
  rw [A.mem_local_range_iff, A.localProj_apply, h₁, h₂]

end Data

end
end CommutingLifts.LieVertices.InducedCorner
