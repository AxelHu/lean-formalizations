module
public import CommutingLifts.LieVerticesIntegralSplit

/-!
# The retained differential is exactly the signed tensor differential
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Flags.Integral.Split

variable {D : Type} [Lattice D] {l z r : D}
variable (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Complement l z r, y.val ≤ t.val → y = t)

variable [Fintype D]
variable (R : Type) [CommRing R]

theorem diagonal (u : Pair l z r → R) (y : Complement l z r)
    (x : Chain l y.val) (v : Chain y.val r) :
    (listing hl hr anti).edge R u ⟨y,x,v⟩ =
      ∑ j : Chain l y.val × Chain y.val r,
        (coefficient (Cut.concat x v) (Cut.concat j.1 j.2) : R) * u ⟨y,j⟩ := by
  let : Fintype (Complement l z r) := inferInstanceAs (Fintype {t : D // t ⊔ z = r ∧ t ⊓ z = l})
  rw [Listing.edge_matrix]
  symm
  let f : Chain l y.val × Chain y.val r → Pair l z r := fun p => ⟨y,p⟩
  have inj : Function.Injective f := fun _ _ h => (Sigma.mk.inj h).2 |> eq_of_heq
  apply Fintype.sum_of_injective f inj
  · rintro ⟨t,j⟩ ht
    have hn : y ≠ t := by
      rintro rfl
      exact ht ⟨j,rfl⟩
    rw [off anti _ _ hn,Int.cast_zero,zero_mul]
  · intro j
    rfl

theorem leibniz (u : Pair l z r → R) (y : Complement l z r)
    (x : Chain l y.val) (v : Chain y.val r) :
    (listing hl hr anti).edge R u ⟨y,x,v⟩ =
      d R l y.val (fun i => u ⟨y,i,v⟩) x +
      (-1 : R) ^ (x.val.card-1) * d R y.val r (fun j => u ⟨y,x,j⟩) v := by
  rw [diagonal,d_apply,d_apply,Fintype.sum_prod_type]
  simp only [tensor,Int.cast_add,apply_ite (Int.cast : ℤ → R),Int.cast_zero,Int.cast_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one,add_mul,ite_mul,zero_mul,sum_add_distrib]
  simp [Finset.mul_sum,mul_assoc]

end Flags.Integral.Split

end LieVertices

end
end CommutingLifts
