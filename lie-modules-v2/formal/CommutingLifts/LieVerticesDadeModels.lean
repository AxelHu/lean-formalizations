module
public import CommutingLifts.LieVerticesDadeCarries

/-!
# Signed augmentation factors as homologies of permuted complexes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
open Box.System
namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

open scoped TensorProduct


namespace Space

variable {a b : Space G K} {s t : Subgroup G → ℤ}

variable [DecidableEq X]

theorem direct_model (G : Type) [Group G] [MulAction G X] [Nonempty X] :
    (positive G K X).Models (direct G K X) := by
  obtain ⟨r⟩ := Retraction.exists_retraction (lin_sq (aug_square (X := X) (K := K)))
  let b := LinearEquiv.ofBijective (read r) ⟨injective r,surjective r⟩
  refine ⟨b.symm,?_⟩
  intro g v
  apply b.injective
  refine Eq.trans ?_ (b.apply_symm_apply (onKernel G K X g v)).symm
  exact (actual r G g (b.symm v)).trans (congrArg (onKernel G K X g) (b.apply_symm_apply v))

theorem reverse_model (G : Type) [Group G] [MulAction G X] [Nonempty X] :
    (negative G K X).Models (reverse G K X) := by
  obtain ⟨r⟩ := Retraction.exists_retraction (lin_sq
    (Morse.Matching.transpose_sq (aug_square (X := X) (K := K))))
  let b := LinearEquiv.ofBijective (form r) (form_bijective r)
  refine ⟨b.symm,?_⟩
  intro g v
  apply b.injective
  refine Eq.trans ?_ (b.apply_symm_apply ((onKernel G K X).dual g v)).symm
  exact (form_action r G g (b.symm v)).trans
    (congrArg ((onKernel G K X).dual g) (b.apply_symm_apply v))

omit [DecidableEq X] [Fintype X] in
theorem only_point (hx : IsEmpty (fixedPoints (⊤ : Subgroup G) X)) :
    Nat.card (fixedPoints (⊤ : Subgroup G) (X ⊕ Unit)) = 1 := by
  rw [← Nat.card_congr (corner (⊤ : Subgroup G) (X := X)),Nat.card_sum]
  simp

end Space
end Dade

end LieVertices

end
end CommutingLifts
