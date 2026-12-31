module
public import CommutingLifts.LieVerticesEulerLocal

/-!
# Every nonidentity p-element has zero trace except free order-p elements
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
namespace Euler

variable {K : Type} [Field K]

open Flags Flags.Partition Flags.Symmetry Dynkin
open scoped Flags.Partition

variable {n p : ℕ} [Fact p.Prime] {P : Subgroup (Sn n)} (g : Sn n)

omit [Fact p.Prime] in
theorem unit (hn : 1 ≤ n) : character (1 : Sn n) = ((n-1).factorial : ℚ) := by
  let := Counting.letter_nonempty hn
  let : FiniteDimensional ℚ (lie ℚ n) := lie_finite ℚ n
  rw [character,map_one,LinearMap.trace_one,Path.lie_dimension ℚ hn]

omit [Fact p.Prime] in
theorem coefficient (h : g.cycleType = Multiset.replicate (n/p) p) (hd : p ∣ n) :
    (-1 : ℚ)^(-((n : ℤ)-1)) * Path.twist ℚ g = -((-1 : ℚ)^(-((n/p : ℕ) : ℤ))) := by
  have hs := g.sign_of_cycleType
  rw [h,Multiset.card_replicate,Multiset.sum_replicate,nsmul_eq_mul,
    Nat.cast_id,Nat.div_mul_cancel hd] at hs
  have eq : Path.twist ℚ g = ((g.sign : ℤ) : ℚ) := by
    exact congrArg (fun a : ℤˣ => ((a : ℤ) : ℚ))
      (@Equiv.Perm.sign_eq_sign_of_equiv _ LinearOrder.toDecidableEq _ _ _ _
        g g (Equiv.refl _) (fun _ => rfl))
  rw [eq,hs,Units.val_pow_eq_pow_val,Int.cast_pow,Units.val_neg,Units.val_one,
    Int.cast_neg,Int.cast_one,← zpow_natCast,← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
  rw [show -((n : ℤ)-1) + ↑(n + n / p) = 1 + ((n/p : ℕ) : ℤ) by omega,
    zpow_add₀ (neg_ne_zero.mpr one_ne_zero),zpow_one,neg_one_mul,
    zpow_neg,← inv_zpow,inv_neg_one]

theorem support (hn : 1 ≤ n) (ne : g ≠ 1) :
    Supported (Subgroup.zpowers g) (Letter n) p ↔
      orderOf g = p ∧ ∀ x : Letter n, g x ≠ x := by
  let := Counting.letter_nonempty hn
  constructor
  · intro hs
    let u : Subgroup.zpowers g := ⟨g,Subgroup.mem_zpowers g⟩
    have hg : g^p = 1 := congrArg Subtype.val (hs.2.1 u)
    exact ⟨orderOf_eq_prime hg ne,fun x hx => ne (congrArg Subtype.val (hs.2.2 u x hx))⟩
  · rintro ⟨ho,hf⟩
    have h : g ∈ Counting.freeElements p (Sn n) (Letter n) :=
      Counting.mem_freeElements.mpr ⟨by rw [← ho,pow_orderOf_eq_one],hf⟩
    exact (Counting.mem_stratum.mp (Counting.generator_supported h)).1

end Euler

end LieVertices

end
end CommutingLifts
