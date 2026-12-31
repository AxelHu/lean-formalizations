module

public import CommutingLifts.LieVerticesPolytabloidIntegral

/-!
# Removing repetitions in integral alternating sums
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Garnir

variable {G : Type} [Group G] (H : Subgroup G)

def base : G ⧸ H := QuotientGroup.mk 1

/-- A transversal whose identity coset is represented by the identity. -/
def rep (q : G ⧸ H) : G := if q = base H then 1 else q.out

theorem rep_base : rep H (base H) = 1 := by simp [rep]

theorem mk_rep (q : G ⧸ H) : (QuotientGroup.mk (rep H q) : G ⧸ H) = q := by
  unfold rep
  split_ifs with h
  · exact h.symm
  · exact Quotient.out_eq q

theorem rep_not_mem {q : G ⧸ H} (h : q ≠ base H) : rep H q ∉ H := by
  intro he
  apply h
  rw [← mk_rep H q, base, QuotientGroup.eq, mul_one]
  exact H.inv_mem he

variable [Fintype G] [Fintype H]

/-- First cancel the positive multiplicity over the integers. In the
coefficient field it need not be invertible and may even vanish. -/
theorem cancel (f : G → ℤ) (hr : ∀ g u, u ∈ H → f (g * u) = f g)
    (hz : ∑ g, f g = 0) : ∑ q : G ⧸ H, f (rep H q) = 0 := by
  let π : G → G ⧸ H := QuotientGroup.mk
  have fib (q : G ⧸ H) :
      ∑ x : {x // π x = q}, f x.val = (Fintype.card H : ℤ) * f (rep H q) := by
    let g := rep H q
    have hg : π g = q := mk_rep H q
    let e : H ≃ {x // π x = q} := {
      toFun := fun u => ⟨g * u.val, (QuotientGroup.mk_mul_of_mem _ u.property).trans hg⟩
      invFun := fun x => ⟨g⁻¹ * x.val, QuotientGroup.eq.mp (hg.trans x.property.symm)⟩
      left_inv := fun u => Subtype.ext (inv_mul_cancel_left g u.val)
      right_inv := fun x => Subtype.ext (mul_inv_cancel_left g x.val) }
    rw [← Equiv.sum_comp e (fun x => f x.val)]
    change ∑ u : H, f (g * u.val) = _
    have he (u : H) := hr g u.val u.property
    simp only [he, sum_const, card_univ, nsmul_eq_mul, g]
  have hn : (Fintype.card H : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Fintype.sum_fiberwise π] at hz
  simp only [fib, ← mul_sum] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn

end Garnir

end
end CommutingLifts.LieVertices.Polytabloid
