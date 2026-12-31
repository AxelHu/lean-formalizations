module
public import CommutingLifts.LieVerticesBoxNatural
public import CommutingLifts.LieVerticesOrbitTest

/-!
# Tensoring with a complex whose ordinary homology is a line
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Box.System
variable {G X Y K : Type} [Group G] [MulAction G X] [MulAction G Y] [Field K]
  [Fintype X] [Fintype Y] (a : System G K X) (b : System G K Y)
  [DecidableEq X] [DecidableEq Y]

open scoped TensorProduct
variable [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p]
    (gp : IsPGroup p G)

include gp in
theorem line_fixed {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (r : Representation K G V) (h : finrank K V = 1) (g : G) (x : V) :
    r g x = x := by
  by_cases hx : x = 0
  · rw [hx,map_zero]
  obtain ⟨y,hy,_,act⟩ := Packet.kernel_fixed gp r 0 (fun _ _ => by simp) x hx rfl
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_ne_zero' y hy).mp h x
  rw [map_smul,act]

include gp in
theorem with_line {n m : ℤ} (ca : a.At ⊥ n) (cb : b.At ⊥ m)
    (h : finrank K b.H = 1) :
    Nonempty (a.space ≃ₗ[MonoidAlgebra K G] (a.prod b).space) := by
  obtain ⟨t,ht⟩ := a.product_action b ca cb
  let f : K ≃ₗ[K] b.H := LinearEquiv.ofFinrankEq K b.H ((finrank_self K).trans h.symm)
  let e : a.H ≃ₗ[K] (a.prod b).H := (TensorProduct.rid K a.H).symm.trans
    ((TensorProduct.congr (LinearEquiv.refl K a.H) f).trans t)
  have eq (x : a.H) : e x = t (x ⊗ₜ[K] f 1) := by
    simp only [e,LinearEquiv.trans_apply,TensorProduct.rid_symm_apply,
      TensorProduct.congr_tmul,LinearEquiv.refl_apply]
  apply Move.equivModule a.rep (a.prod b).rep e
  intro g v
  rw [eq,eq,ht,line_fixed gp b.rep h]

end Box.System

end LieVertices

end
end CommutingLifts
