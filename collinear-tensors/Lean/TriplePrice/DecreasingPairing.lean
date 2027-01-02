module
public import TriplePrice.CornerSums
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

/-!
# Testing prefix inequalities by decreasing weights

Remove the last positive step. All ties and zero weights are allowed.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Finset Pin Corner
variable {J : Type*} [Fintype J] [LinearOrder J]

theorem pair_le (x y : J → ℝ) (h : ∀ k, initialSum x k ≤ initialSum y k)
    (q : J → ℝ) (hq : Antitone q) (hn : ∀ j, 0 ≤ q j) :
    ∑ j, q j * x j ≤ ∑ j, q j * y j := by
  suffices hs : ∀ S : Finset J, (∀ j ∉ S, q j = 0) →
      ∑ j, q j * x j ≤ ∑ j, q j * y j from hs univ (by simp)
  intro S
  induction S using Finset.strongInductionOn generalizing q with
  | _ S ih =>
    intro hz
    by_cases he : S.Nonempty
    · let k := S.max' he
      have hk : k ∈ S := S.max'_mem he
      let r j := q j - q k
      let u j := if j ≤ k then r j else 0
      have h₀ (j) : 0 ≤ u j := by
        unfold u r
        split
        · exact sub_nonneg.mpr (hq (by assumption))
        · exact le_rfl
      have h₁ : Antitone u := by
        intro i j hij
        by_cases hj : j ≤ k
        · simp only [u, ite_eq_left hj, ite_eq_left (hij.trans hj)]
          exact sub_le_sub (hq hij) le_rfl
        rw [show u j = 0 from ite_eq_right hj]
        exact h₀ i
      have h₂ (j) (hj : j ∉ S.erase k) : u j = 0 := by
        by_cases e : j = k
        · simp [u,r,e]
        have hjs : j ∉ S := fun h => hj (mem_erase.mpr ⟨e,h⟩)
        by_cases hj' : j ≤ k
        · have heq : q k = 0 := le_antisymm ((hq hj').trans_eq (hz _ hjs)) (hn _)
          simp [u,r,hj',heq,hz j hjs]
        exact ite_eq_right hj'
      have eq (z : J → ℝ) : ∑ j, q j * z j =
          ∑ j, u j * z j + q k * initialSum z k := by
        rw [initialSum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        by_cases hj : j ≤ k
        · simp only [u, r, ite_eq_left hj, sub_mul, sub_add_cancel]
        have hjs : j ∉ S := fun hh => hj (le_max' S j hh)
        simp [u, hj, hz j hjs]
      rw [eq, eq]
      exact add_le_add (ih _ (erase_ssubset hk) u h₁ h₀ h₂)
        (mul_le_mul_of_nonneg_left (h k) (hn k))
    have hz' : ∀ j, q j = 0 := fun j => hz j (fun hj => he ⟨_,hj⟩)
    simp [hz']

variable {V : Type*} [Fintype V]

omit [LinearOrder J] in
theorem mean_pair (q : J → ℝ) (w : V → ℝ) (s : V → J → ℝ) :
    ∑ j, q j * mean w s j = ∑ v, w v * ∑ j, q j * s v j := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end TriplePrice.Flags
