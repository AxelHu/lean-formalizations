module

public import CommutingLifts.LieVerticesInducedCornerRange

/-!
# Truncating induced functions to an intermediate subgroup
-/

@[expose] public section

namespace CommutingLifts.LieVertices.InducedCorner
noncomputable section

open Module Actual
open scoped TensorProduct
open scoped Classical

variable {G : Type} [Group G] {P N : Subgroup G}
    (K S : Type) [Field K] [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] (hp : P ≤ N)

/-- The projection onto functions supported on N. -/
def cut : Module.End K (indSpace K P S) where
  toFun f := ⟨fun g => if g ∈ N then f.val g else 0, by
    intro g p
    dsimp only
    rw [N.mul_mem_cancel_right (hp p.property), f.property]
    split <;> simp⟩
  map_add' f f' := by
    apply Subtype.ext
    funext g
    change (if g ∈ N then f.val g + f'.val g else 0) =
      (if g ∈ N then f.val g else 0) + (if g ∈ N then f'.val g else 0)
    split <;> simp
  map_smul' c f := by
    apply Subtype.ext
    funext g
    change (if g ∈ N then c • f.val g else 0) = c • (if g ∈ N then f.val g else 0)
    split <;> simp

theorem cut_apply (f : indSpace K P S) (g : G) :
    (cut K S hp f).val g = if g ∈ N then f.val g else 0 := rfl

theorem cut_cut (f : indSpace K P S) : cut K S hp (cut K S hp f) = cut K S hp f := by
  apply Subtype.ext
  funext g
  rw [cut_apply, cut_apply]
  split <;> rfl

theorem cut_idempotent : IsIdempotentElem (cut K S hp) :=
  LinearMap.ext (cut_cut K S hp)

theorem cut_shift (z : N) (f : indSpace K P S) :
    cut K S hp (shift z.val f) = shift z.val (cut K S hp f) := by
  apply Subtype.ext
  funext g
  change (if g ∈ N then f.val (z.val⁻¹ * g) else 0) =
    if z.val⁻¹ * g ∈ N then f.val (z.val⁻¹ * g) else 0
  rw [N.mul_mem_cancel_left (N.inv_mem z.property)]

theorem cut_fixed_iff (f : indSpace K P S) :
    cut K S hp f = f ↔ ∀ g ∉ N, f.val g = 0 := by
  constructor
  · intro he g hg
    rw [← he, cut_apply, ite_eq_right hg]
  intro hf
  apply Subtype.ext
  funext g
  rw [cut_apply]
  split
  · rfl
  next hg => exact (hf g hg).symm

theorem mem_cut_range (f : indSpace K P S) :
    f ∈ (cut K S hp).range ↔ ∀ g ∉ N, f.val g = 0 := by
  rw [← cut_fixed_iff K S hp f]
  constructor
  · rintro ⟨u, rfl⟩
    exact cut_cut K S hp u
  exact fun hf => ⟨f, hf⟩

end
end CommutingLifts.LieVertices.InducedCorner
