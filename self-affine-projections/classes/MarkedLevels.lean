import LocalGrowth

noncomputable section
namespace FlagRecovery.Density
open Finset

namespace Cells
open Real

variable {Ω : Type*} {T : Tree Ω} {p q : Ω → ℝ} {X : Ω → ℕ → ℝ}
  {n m L : ℕ} {a : ℝ} {Q : Finset Ω}

namespace Law
variable (h : Law T p q X)
include h

open Growth
variable {δ : ℝ} {mark : ℕ → Ω → ℝ}

theorem paid_on_cell (ha : 0 < a) (hd : 0 < δ)
    (hQ : Q ∈ T.levels n)
    (hm : ∀ x ∈ T.root, mark n x ≤ 1)
    (ht : ∀ x ∈ Q, 0 < mark n x → 0 < q x →
      Nonempty (Test T p q a δ L n Q)) :
    rate a * (δ/4) * (∑ x ∈ Q, q x * mark n x) ≤
      ∑ x ∈ Q, q x * payment (X x) a L n := by
  have hr := rate_pos ha
  by_cases hgood : Nonempty (Test T p q a δ L n Q)
  · apply le_trans _ (h.local_growth ha hQ hgood.some)
    refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
    intro x hx
    have hi := T.subset n Q hQ hx
    exact mul_le_of_le_one_right (h.event x hi) (hm x hi)
  · apply le_trans (b:=0)
    · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      apply sum_nonpos
      intro x hx
      obtain hq|hq := (h.event x (T.subset n Q hQ hx)).eq_or_lt
      · simp [← hq]
      exact mul_nonpos_of_nonneg_of_nonpos hq.le
        (le_of_not_gt (fun hg => hgood (ht x hx hg hq)))
    · apply sum_nonneg
      intro x hx
      apply mul_nonneg (h.event x (T.subset n Q hQ hx))
      unfold payment
      split <;> positivity

theorem paid (ha : 0 < a) (hd : 0 < δ)
    (hm : ∀ i < L, ∀ x ∈ T.root, mark i x ≤ 1)
    (ht : ∀ i < L, ∀ Q ∈ T.levels i, ∀ x ∈ Q, 0 < mark i x → 0 < q x →
      Nonempty (Test T p q a δ L i Q)) :
    rate a * (δ/4) * (∑ x ∈ T.root, q x * ∑ i ∈ range L, mark i x) ≤
      (∑ x ∈ T.root, q x) * (-log ((∑ y ∈ T.root, q y)/(∑ y ∈ T.root, p y))) := by
  apply le_trans _ (h.budget ha L)
  simp only [mul_sum (s:=range L)]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i hi
  have h₁ := mem_range.mp hi
  rw [T.split i, T.split i (fun x => q x * payment (X x) a L i), mul_sum]
  exact sum_le_sum (fun Q hQ => h.paid_on_cell ha hd hQ (hm i h₁) (ht i h₁ Q hQ))

end Law
end Cells
end FlagRecovery.Density
