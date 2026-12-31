module
public import CommutingLifts.LieVerticesEulerCharacter

/-!
# The rational Lie character on every element of prime power order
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

theorem formula (hn : 1 ≤ n) (hg : IsPGroup p (Subgroup.zpowers g)) :
    character g = if g = 1 then ((n-1).factorial : ℚ)
      else if orderOf g = p ∧ (∀ x : Letter n, g x ≠ x) then
        -(Counting.localSize p n 1 : ℚ) else 0 := by
  by_cases h : g = 1
  · rw [ite_eq_left h,h,unit hn]
  rw [ite_eq_right h]
  have he := character_formula g hn
  by_cases hs : Supported (Subgroup.zpowers g) (Letter n) p
  · obtain ⟨ho,hf⟩ := (support g hn h).mp hs
    have ha := (Nat.card_zpowers g).trans ho
    have ht := Marks.letters hs
    rw [ha] at ht
    have hd : p ∣ n := ⟨_,ht⟩
    have hc := (Counting.full_cycles hd g).mpr
      ⟨by rw [← ho,pow_orderOf_eq_one],hf⟩
    rw [← mul_assoc,coefficient g hc hd,prime_value hg hn hs ha,neg_mul,neg_eq_iff_eq_neg,
      ← mul_neg] at he
    rw [ite_eq_left (And.intro ho hf)]
    exact mul_left_cancel₀ (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he
  · have ht := left_ne_zero_of_mul (show Path.twist ℚ g * Path.twist ℚ g ≠ 0 by
      rw [Path.twist_sq]; exact one_ne_zero)
    rw [zero_if hg hn hs] at he
    rw [ite_eq_right (mt (support g hn h).mpr hs)]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))).resolve_left ht

end Euler

end LieVertices

end
end CommutingLifts
