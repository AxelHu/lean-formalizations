module
public import PrefixChoice.PatternAvoidance

/-!
# A fractional cover bounds the terminal list and its prefixes
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable [Fintype X]

def Cover (H : α → X → Prop) (c : X → ℝ) :=
  (∀ b, 0 ≤ c b) ∧ ∀ x, 1 ≤ ∑ b, if H x b then c b else 0

theorem Cover.product {c : X → ℝ} (h : Cover H c) (x : Fin n → α) :
    1 ≤ ∑ b : Fin n → X, if hits H x b then ∏ i, c (b i) else 0 := by
  let f (i : Fin n) (y : X) := if H (x i) y then c y else 0
  have hp : 1 ≤ ∏ i, ∑ y, f i y := one_le_prod₀ (fun i _ => h.2 (x i))
  rw [Fintype.prod_sum f] at hp
  apply le_trans hp
  apply le_of_eq
  refine sum_congr rfl fun b _ => ?_
  by_cases he : hits H x b
  · rw [ite_eq_left he]
    exact prod_congr rfl (fun i _ => ite_eq_left (he i))
  · rw [ite_eq_right he]
    unfold hits at he
    push Not at he
    obtain ⟨i,hi⟩ := he
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem Cover.size {c : X → ℝ} (h : Cover H c)
    (hc : ∀ b : Fin n → X, #(read H T b) ≤ K) :
    (#(nodes T n) : ℝ) ≤ K * (∑ x, c x)^n := by
  let f (x : Fin n → α) (b : Fin n → X) :=
    if hits H x b then ∏ i, c (b i) else 0
  calc
    _ = ∑ _x ∈ nodes T n, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ nodes T n, ∑ b, f x b := sum_le_sum fun x _ => h.product x
    _ = ∑ b, ∑ x ∈ nodes T n, f x b := sum_comm
    _ ≤ ∑ b : Fin n → X, (K : ℝ) * ∏ i, c (b i) := by
      apply sum_le_sum
      intro b _
      unfold f
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc b))
        (prod_nonneg fun i _ => h.1 _)
    _ = _ := by
      rw [← mul_sum,← Fintype.prod_sum (fun (_ : Fin n) => c),
        prod_const,card_univ,Fintype.card_fin]

theorem Cover.all_levels {c : X → ℝ} (h : Cover H c) (hc : Capped H T K n)
    (hj : j ≤ n) : (#(nodes T j) : ℝ) ≤ K * (∑ x, c x)^j :=
  h.size (hc j hj)

end PrefixChoice.Window
