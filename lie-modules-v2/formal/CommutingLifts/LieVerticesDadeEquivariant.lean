module
public import CommutingLifts.LieVerticesDadeDual

/-!
# The augmentation pairing is perfect and equivariant for every finite permutation action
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

variable [DecidableEq X]

variable (r : Retraction (lin (aug X K)ᵀ))

theorem form_action (G : Type) [Group G] [MulAction G X] (g : G)
    (a : (reverse G K X).H) :
    form r ((reverse G K X).rep g a) = (onKernel G K X).dual g (form r a) := by
  apply LinearMap.ext
  intro v
  have hh := (reverse G K X).move r g _ (r.closed a)
  have he := (congrArg ((reverse G K X).rep g) (r.retract a).symm).trans hh
  rw [he]
  refine (pairing r _ ((reverse G K X).closes g _ (r.closed a)) v).trans ?_
  let f (i : X) := r.ι a (Sum.inl i) * v.val (g • i)
  change _ = ∑ i, r.ι a (Sum.inl i) * v.val (g⁻¹⁻¹ • i)
  simp_rw [inv_inv]
  refine Eq.trans ?_ (Equiv.sum_comp (toPerm g⁻¹ : Equiv.Perm X) f)
  apply sum_congr rfl
  intro i _
  change r.ι a (Sum.inl (g⁻¹ • i)) * v.val i =
    r.ι a (Sum.inl (g⁻¹ • i)) * v.val (g • g⁻¹ • i)
  rw [smul_inv_smul]

variable [Nonempty X]

theorem form_bijective : Function.Bijective (form r) := by
  obtain ⟨t⟩ := Retraction.exists_retraction (lin_sq (aug_square (X := X) (K := K)))
  let b := LinearEquiv.ofBijective (read t) ⟨injective t,surjective t⟩
  refine ⟨form_injective r,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (form_injective r)⟩
  rw [Subspace.dual_finrank_eq,(pivot (Classical.arbitrary X) K).equal_rank aug_step aug_square]
  exact b.finrank_eq

end Dade

end LieVertices

end
end CommutingLifts
