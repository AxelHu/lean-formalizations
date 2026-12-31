module

public import CommutingLifts.LieVerticesHigherRows

/-!
# Tensor differential and alternating vertical operators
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

structure Vertical (ρ : Rep R G A) where
  v : Bool → End R A
  move : ∀ b, Equivariant ρ ρ (v b)
  vanish : ∀ b x, v (!b) (v b x) = 0

variable {ρ : Rep R G A} (V : Vertical ρ)

def diff : ∀ n, Bool → Tot C n A →ₗ[R] Tot C (n+1) A
  | 0, _ => 0
  | n+1, b => join.comp (((C.d ρ (n+1)).comp front).prod
      (head.comp ((post (V.v b)).comp front) - (diff n (!b)).comp back))

@[simp] theorem d_front {n : ℕ} (b : Bool) (x : Tot C (n+1) A) :
    front (diff C V (n+1) b x) = C.d ρ (n+1) (front x) := rfl

@[simp] theorem d_back {n : ℕ} (b : Bool) (x : Tot C (n+1) A) :
    back (diff C V (n+1) b x) =
      head (post (V.v b) (front x)) - diff C V n (!b) (back x) := rfl

theorem d_head {n : ℕ} (b : Bool) (x : Row C (n+1) A) :
    diff C V (n+1) b (head x) =
      head (C.d ρ (n+1) x) + join (0,head (post (V.v b) x)) := by
  apply Tensor.split
  · rw [d_front,front_head,map_add,front_head,front_join,add_zero]
  rw [d_back,front_head,back_head,map_zero,sub_zero,map_add,back_head,back_join,zero_add]

theorem d_head_fixed {n : ℕ} (b : Bool) {x : Row C (n+1) A}
    (hx : post (V.v b) x = 0) : diff C V (n+1) b (head x) = head (C.d ρ (n+1) x) := by
  rw [d_head,hx,map_zero,show join ((0 : Row C (n+2) A),0) = 0 from map_zero _,add_zero]

theorem square (n : ℕ) (b : Bool) (x : Tot C n A) :
    diff C V (n+1) b (diff C V n b x) = 0 := by
  induction n generalizing b with
  | zero => exact map_zero _
  | succ n ih =>
    apply Tensor.split
    · rw [d_front,d_front,C.square,map_zero]
    rw [d_back,d_front,d_back,map_sub,ih,sub_zero,d_head_fixed _ _ _ (x := post (V.v b) (front x))
        (funext fun t => V.vanish b (front x t)),
      C.natural _ _ _ (V.move b),sub_self,map_zero]

end Tensor

end
end CommutingLifts.LieVertices.Higher
