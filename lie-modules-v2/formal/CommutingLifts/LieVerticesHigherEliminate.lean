module

public import CommutingLifts.LieVerticesHigherNaturality

/-!
# Eliminate positive cyclic rows without a comparison-map hypothesis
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

variable {ρ : Rep R G A} (V : Vertical ρ)

def ExactColumns : Prop :=
  ∀ b x, V.v (!b) x = 0 → ∃ y, V.v b y = x

theorem eliminate (hv : ExactColumns V) (n : ℕ) (b : Bool) (x : Tot C (n+1) A)
    (hx : back (diff C V (n+1) b x) = 0) :
    ∃ (y : Row C (n+1) A) (t : Tot C n A),
      post (V.v b) y = 0 ∧ head y + diff C V n b t = x := by
  induction n generalizing b with
  | zero =>
    have ht := empty (back x)
    rw [d_back,ht,map_zero,sub_zero] at hx
    refine ⟨front x,0,?_,?_⟩
    · exact congrArg front hx
    rw [map_zero,add_zero]
    exact head_of_back ht
  | succ n ih =>
    rw [d_back,sub_eq_zero] at hx
    obtain ⟨z,r,hz,hr⟩ := ih (!b) (back x) (by rw [← hx,back_head])
    choose w hw using fun i => hv b (z i) (congrFun hz i)
    let t : Tot C (n+1) A := join (w,-r)
    have ht : back (diff C V (n+1) b t) = back x := by
      unfold t
      rw [d_back,front_join,back_join,show post (V.v b) w = z from funext hw,
        map_neg,sub_neg_eq_add,hr]
    let u := x - diff C V (n+1) b t
    have hu : back u = 0 := by unfold u; rw [map_sub,ht,sub_self]
    have hd : back (diff C V (n+2) b u) = 0 := by
      unfold u
      rw [map_sub,square,sub_zero,d_back,hx,sub_self]
    rw [d_back,hu,map_zero,sub_zero] at hd
    refine ⟨front u,t,?_,?_⟩
    · exact congrArg front hd
    rw [head_of_back hu]
    exact sub_add_cancel _ _

end Tensor

end
end CommutingLifts.LieVertices.Higher
