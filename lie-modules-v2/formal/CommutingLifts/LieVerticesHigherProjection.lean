module

public import CommutingLifts.LieVerticesHigherOutgoing

/-!
# Cochain lifts and the genuine kernel group
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B I A : Type} [CommRing R] [Group G] [CommGroup B] [AddCommGroup A] [Module R A]

namespace Line

variable (χ : Option I → G →* B) (ρ : Rep R G A)

open Tensor

variable [Fintype B] [Fintype I] (C : Model R G) (s : B) (hs : Generates s)

def projection (n : ℕ) : Arrow (source χ ρ C s hs n) (target ρ C B n) where
  l := out C n
  m := outNeg C (n+1)
  comm x := by
    change Tot C (n+1) (Families I B A) at x
    let V := scalar ρ (Fintype.card B : R)
    let v := send C (n+2) (diff C (cyclic (middle χ ρ) s) (n+1) false x)
    change (front v,-back v) =
      (C.d ρ (n+1) (front (send C (n+1) x)),diff C V n true (back (send C (n+1) x)))
    unfold v V
    rw [send_diff χ ρ C s hs (n+1) x,d_front,d_zero_side,neg_neg]
    rfl

theorem earlier_image (n : ℕ) (x : Tot C n (Families I B A)) :
    (projection χ ρ C s hs n).l (diff C (cyclic (middle χ ρ) s) n false x) =
      (target ρ C B n).u ((cut C n (send C n x)).1,-(cut C n (send C n x)).2) := by
  let v := send C (n+1) (diff C (cyclic (middle χ ρ) s) n false x)
  change (front v,back v) = (C.d ρ n (cut C n (send C n x)).1,
      before C (scalar ρ (Fintype.card B : R)) n true (-(cut C n (send C n x)).2))
  unfold v
  rw [send_diff χ ρ C s hs,full_front,d_zero_side,map_neg]

theorem lift (n : ℕ) (t : (target ρ C B n).left) :
    ∃ a, (source χ ρ C s hs n).u a = 0 ∧ (projection χ ρ C s hs n).l a =
      (target ρ C B n).u t := by
  let w : Row C n A × Tot C n.pred A := (t.1,-t.2)
  obtain ⟨v,hv⟩ := post_onto (J := rows C n) (a := aug R I B A) aug_onto
    ((cut C n).symm w)
  have he : cut C n (send C n v) = w := (congrArg (cut C n) hv).trans
    ((cut C n).apply_symm_apply w)
  refine ⟨diff C (cyclic (middle χ ρ) s) n false v,Tensor.square _ _ _ _ _,?_⟩
  rw [earlier_image]
  apply congrArg (target ρ C B n).u
  change ((cut C n (send C n v)).1,-(cut C n (send C n v)).2) = t
  rw [he]
  exact Prod.ext rfl (neg_neg _)

def kernelIso (n : ℕ) :
    (tensorModel C s hs).H (recursion χ ρ) (n+1) ≃ₗ[R] (projection χ ρ C s hs n).kernel.H :=
  (tensorModel C s hs).kernelIso n _ (i := (kerAug R I B A).subtype) (a := aug R I B A)
    Subtype.val_injective (recursive_move χ ρ)
    (fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩)
    (out_kernel C n) (neg_kernel C (n+1))

end Line

end
end CommutingLifts.LieVertices.Higher
