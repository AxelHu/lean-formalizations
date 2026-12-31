module

public import CommutingLifts.LieVerticesHigherDifferential

/-!
# Maps of tensor rows and degree zero
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

namespace Tensor

variable (C : Model R G)

variable {ρ : Rep R G A} {σ : Rep R G M} (V : Vertical ρ) (U : Vertical σ)

theorem post_head {n : ℕ} (f : A →ₗ[R] M) (x : Row C (n+1) A) :
    post f (head x) = head (post f x) := by
  apply Tensor.split
  · rw [front_post,front_head,front_head]
  rw [back_post,back_head,map_zero,back_head]

theorem natural (f : A →ₗ[R] M) (hf : Equivariant ρ σ f)
    (hv : ∀ b x, f (V.v b x) = U.v b (f x)) (n : ℕ) (b : Bool) (x : Tot C n A) :
    diff C U n b (post f x) = post f (diff C V n b x) := by
  induction n generalizing b with
  | zero => exact (map_zero _).symm
  | succ n ih =>
    apply Tensor.split
    · rw [d_front,front_post,front_post,d_front,C.natural _ _ _ hf]
    rw [d_back,front_post,back_post,ih,back_post,d_back,map_sub,post_head]
    exact congrArg (fun y => head y - post f (diff C V n (!b) (back x)))
      (funext fun i => (hv b (front x i)).symm)

theorem start (b : Bool) (x : Tot C 1 A) :
    diff C V 1 b x = 0 ↔ Fixed ρ (front x C.pt) ∧ V.v b (front x C.pt) = 0 := by
  constructor
  · intro h
    have hs := congrArg front h
    rw [d_front,map_zero] at hs
    have ht := congrArg back h
    rw [d_back,empty (back x),map_zero,sub_zero,map_zero] at ht
    exact ⟨(C.start _ _).mp hs,congrFun (congrArg front ht) C.pt⟩
  rintro ⟨h,k⟩
  apply Tensor.split
  · rw [d_front,map_zero,C.start]
    exact h
  have hz : post (V.v b) (front x) = 0 := by
    funext i
    rw [C.unique i]
    exact k
  rw [d_back,empty (back x),map_zero,hz,map_zero,sub_zero,map_zero]

end Tensor

end
end CommutingLifts.LieVertices.Higher
