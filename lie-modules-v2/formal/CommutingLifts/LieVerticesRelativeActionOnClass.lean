module
public import CommutingLifts.LieVerticesAffineSource

/-!
# Relabelled chain representatives for arbitrary finite permutation matrices
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open FlagAction Differential

theorem outer_class {X G K : Type} [Group G] [MulAction G X] [Fintype X]
    [DecidableEq X] [Field K] {d : Matrix X X K}
    (hd : ∀ (g : G) i j, d (g • i) (g • j) = d i j) (sq : d*d = 0)
    (γ : G) (v w : LinearMap.ker (lin d))
    (he : ∀ s, w.val (γ • s) = v.val s) :
    outer hd sq γ ((boundaries (lin d)).mkQ v) = (boundaries (lin d)).mkQ w := by
  let σ := MulAction.toPermHom G X
  let m := cyclePerm (σ γ) (hd γ)
  refine (read_mk sq (LinearEquiv.refl K _) m v).trans ?_
  refine congrArg (boundaries (lin d)).mkQ (Subtype.ext ?_)
  funext j
  obtain ⟨i,rfl⟩ := (σ γ).surjective j
  change ∑ k, perm K (σ γ) (σ γ i) k * v.val k = w.val (γ • i)
  rw [he]
  simp [perm,ite_mul]

end
end CommutingLifts.LieVertices.Relative
