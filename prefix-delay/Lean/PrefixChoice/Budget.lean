module
public import PrefixChoice.Coin

/-!
# The product cost of a single column
-/

@[expose] public section
namespace PrefixChoice.Delay
open Finset
open scoped Classical

variable {J A : Type*} [Fintype J] [Fintype A] {p v : ℕ}

noncomputable def marks (p : ℕ) (u : J → ℤ) :=
  univ.filter fun j => (p : ℤ) ∣ u j

theorem mark_budget {u : J → ℤ} (h : ¬ (p : ℤ)^(v+1) ∣ ∏ j, u j) :
    (marks p u).card ≤ v := by
  by_contra! hc
  apply h
  have hd := prod_dvd_prod_of_subset (marks p u) univ u (subset_univ _)
  refine dvd_trans (pow_dvd_pow _ hc) (dvd_trans ?_ hd)
  rw [← prod_const]
  exact prod_dvd_prod_of_dvd _ _ fun _ hj => (mem_filter.mp hj).2

noncomputable def faults (p : ℕ) (l : J → Bool → A → Prop)
    (w : J → Bool → A → ℤ) :=
  univ.filter fun j => spoiled p (l j) (w j)

noncomputable def score (t : ℚ) (l : J → Bool → A → Prop)
    (w : J → Bool → A → ℤ) (s : J → Trial A p) :=
  ∏ j, weight p t (paid (l j) (w j) (s j))

variable {t : ℚ} {l : J → Bool → A → Prop} {w : J → Bool → A → ℤ}

theorem score_min (ht : 0 ≤ t) (hu : t ≤ 1) {s : J → Trial A p}
    (hw : ¬ (p : ℤ)^(v+1) ∣ ∏ j, paid (l j) (w j) (s j)) :
    t^v ≤ score t l w s := by
  have h := pow_le_pow_of_le_one ht hu (mark_budget hw)
  simpa only [score,weight,← prod_filter,prod_const,marks] using h

theorem score_total [Fact p.Prime] [DecidableEq J] [DecidableEq A] (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∑ s : J → Trial A p, score t l w s ≤
    (Fintype.card (J → Trial A p) : ℚ) * rate p t ^ (faults p l w).card := by
  unfold score
  rw [← Fintype.prod_sum (fun j (s : Trial A p) => weight p t (paid (l j) (w j) s))]
  let b (j : J) := if spoiled p (l j) (w j) then rate p t else 1
  calc
    _ ≤ ∏ j, (Fintype.card (Trial A p) : ℚ) * b j :=
      prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => (weight_range ht hu _ _).1))
        (fun _ _ => trial_avg ht hu)
    _ = _ := by
      unfold b faults
      rw [prod_mul_distrib,← prod_filter,prod_const,prod_const,card_univ,
        Fintype.card_fun,Nat.cast_pow]

end PrefixChoice.Delay
