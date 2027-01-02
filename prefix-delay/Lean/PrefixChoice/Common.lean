module
public import PrefixChoice.Budget

/-!
# One sample for all leaves and the entire height
-/

@[expose] public section
namespace PrefixChoice.Delay
open Finset
open scoped Classical

variable {J A X : Type*} [Fintype J] [Fintype A] [Fintype X]
variable {p m v : ℕ} {t : ℚ}

noncomputable def excluded (m v : ℕ) (l : J → Bool → A → Prop)
    (w : X → J → Bool → A → ℤ) (s : J → Trial A p) :=
  univ.filter fun x => m ≤ (faults p l (w x)).card ∧
    ¬ (p : ℤ)^(v+1) ∣ ∏ j, paid (l j) (w x j) (s j)

theorem choose_common [DecidableEq A] [DecidableEq J] [Fact p.Prime]
    (m v : ℕ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (l : J → Bool → A → Prop) (w : X → J → Bool → A → ℤ) :
    ∃ s : J → Trial A p, ((excluded m v l w s).card : ℚ) * t^v ≤
      (Fintype.card X : ℚ) * rate p t ^ m := by
  let S := (J → Trial A p)
  let f (x : X) (s : S) := if x ∈ excluded m v l w s then t^v else 0
  have bound (x : X) : ∑ s : S, f x s ≤ (Fintype.card S : ℚ) * rate p t ^ m := by
    by_cases hx : m ≤ (faults p l (w x)).card
    · have localBound (s : S) : f x s ≤ score t l (w x) s := by
        unfold f
        split
        · rename_i he
          exact score_min ht hu (mem_filter.mp he).2.2
        · exact prod_nonneg fun _ _ => (weight_range ht hu _ _).1
      have hr := rate_range ht hu p
      exact (sum_le_sum (fun s _ => localBound s)).trans ((score_total ht hu).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.1 hr.2 hx) (by positivity)))
    have hz (s : S) : f x s = 0 := by simp [f,excluded,hx]
    simp only [hz,sum_const_zero]
    exact mul_nonneg (by positivity) (pow_nonneg (rate_range ht hu p).1 _)
  have h : ∑ s : S, (∑ x, f x s) ≤
      ∑ _s : S, (Fintype.card X : ℚ) * rate p t ^ m := by
    rw [sum_comm]
    refine (sum_le_sum fun x _ => bound x).trans ?_
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (mul_left_comm _ _ _)
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le univ_nonempty h
  refine ⟨s,?_⟩
  simpa only [f,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] using hs

end PrefixChoice.Delay
