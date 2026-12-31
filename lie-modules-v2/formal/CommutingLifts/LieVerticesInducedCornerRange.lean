module

public import CommutingLifts.LieVerticesInducedCornerProjection

/-!
# The image of the right-translation projection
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

variable [Fintype D] [DecidableEq D]

theorem shift_mem_range (z : G) {f : indSpace K P S} (hf : f ∈ A.proj.range) :
    shift z f ∈ A.proj.range := by
  rw [A.mem_range_iff, A.proj_shift, A.mem_range_iff.mp hf]

/-- The actual shift restricted to the image. -/
def rangeShift (z : G) (f : A.proj.range) : A.proj.range :=
  ⟨shift z f.val, A.shift_mem_range z f.property⟩

theorem rangeShift_val (z : G) (f : A.proj.range) :
    (A.rangeShift z f).val = shift z f.val := rfl

/-- Restriction of the descent map to the image. The inverse contracts at the identity. -/
def rangeEquiv : A.proj.range ≃ₗ[K] indSpace K H A.tensorRep.asModule where
  toFun f := A.descend f.val
  invFun F := ⟨A.embed F, A.mem_range_iff.mpr (A.proj_embed F)⟩
  left_inv f := Subtype.ext (A.mem_range_iff.mp f.property)
  right_inv F := A.descend_embed F
  map_add' f f' := map_add A.descend f.val f'.val
  map_smul' r f := map_smul A.descend r f.val

theorem rangeEquiv_apply (f : A.proj.range) : A.rangeEquiv f = A.descend f.val := rfl

theorem rangeEquiv_symm_apply (F : indSpace K H A.tensorRep.asModule) :
    (A.rangeEquiv.symm F).val = A.embed F := rfl

theorem rangeEquiv_shift (z : G) (f : A.proj.range) :
    A.rangeEquiv (A.rangeShift z f) = shift z (A.rangeEquiv f) :=
  A.descend_shift z f.val

theorem rangeEquiv_symm_shift (z : G) (F : indSpace K H A.tensorRep.asModule) :
    A.rangeEquiv.symm (shift z F) = A.rangeShift z (A.rangeEquiv.symm F) :=
  Subtype.ext (A.embed_shift z F)

/-- The equivalence identifies a projected vector with the original descent. -/
theorem rangeEquiv_proj (f : indSpace K P S) :
    A.rangeEquiv (A.proj.rangeRestrict f) = A.descend f :=
  A.descend_embed (A.descend f)

theorem rangeEquiv_value (f : A.proj.range) (g : G) :
    A.value (A.rangeEquiv f) g = ∑ d, A.σ (A.l d) (f.val.val (g * (A.l d).val)) ⊗ₜ[K] A.atom d :=
  A.value_descend f.val g

end Data

end
end CommutingLifts.LieVertices.InducedCorner
