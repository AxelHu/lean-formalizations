module
public import PrefixChoice.ArrayTests

/-!
# Finite weighted lower certificates for both multipliers

For each index one can choose a different target and a different test.
Numbers of rows and of copies are integers. Clearing denominators of finite
test probabilities gives the weights used here. All prices count in halves.
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset
open scoped Classical

variable {R X I J : Type} [Fintype R] [Fintype X] [Fintype I] [Fintype J]

def multiplier (b : Bool) (d : ℤ) := if b then 2 * d else d

noncomputable def fee (b : Bool) (p w : I → X → ℤ) :=
  if b then bill p w else if ¬2 ∣ value p w then 2 else 0

theorem fee_le (b : Bool) (p w : I → X → ℤ) : fee b p w ≤ 2 := by
  cases b
  · unfold fee
    simp only [Bool.false_eq_true,ite_false]
    split <;> decide
  exact bill_le _ _

theorem local_price [Nonempty I] {f : R → I → X → ℤ} {t : I → X}
    {S : Type} [Fintype S] {u v : R → S → ℤ} {d : ℤ} {b : Bool}
    (h : Table f t u v (multiplier b d)) (hd : ¬2 ∣ d)
    (w : I → X → ℤ) (hw : column w t = 1) :
    2 * Fintype.card S ≤ ∑ r, fee b (f r) w := by
  cases b
  · simp only [fee,Bool.false_eq_true,ite_false,← sum_filter,sum_const,smul_eq_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (Table.unit_price h hd w hw)
  exact Table.twice_price h hd w hw

/-- The same product rows pay all mixed demands. The last hypothesis is
a finite inequality on individual rows, independent of the decoders. -/
theorem tariff [Nonempty I] (f : R → I → X → ℤ) (m : J → ℕ)
    (b : J → Bool) (w : J → I → X → ℤ) (weight : J → ℕ) (budget : ℕ)
    (h : ∀ j, ∃ (t : I → X) (u v : R → Fin (m j) → ℤ) (d : ℤ),
      Table f t u v (multiplier (b j) d) ∧ ¬2 ∣ d ∧ column (w j) t = 1)
    (hw : ∀ r, ∑ j, weight j * fee (b j) (f r) (w j) ≤ budget) :
    2 * ∑ j, weight j * m j ≤ Fintype.card R * budget := by
  rw [mul_sum]
  calc
    _ ≤ ∑ j, ∑ r, weight j * fee (b j) (f r) (w j) := by
      refine sum_le_sum fun j _ => ?_
      obtain ⟨t,u,v,d,ht,hd,hg⟩ := h j
      have hs := local_price ht hd (w j) hg
      rw [Fintype.card_fin] at hs
      rw [← mul_sum,mul_left_comm]
      exact Nat.mul_le_mul_left _ hs
    _ ≤ _ := by
      rw [sum_comm]
      exact (sum_le_sum fun r _ => hw r).trans_eq (by simp)

end PrefixChoice.Stencil
