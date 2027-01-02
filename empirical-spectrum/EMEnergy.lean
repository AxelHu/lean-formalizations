import EMCharacters

/-! # The full weighted second moment over grid translates -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

open scoped ComplexConjugate
variable {α : Type*} {Q : ℕ} {ζ : ℂ}

theorem sum_square (s : Finset α) (f : α → ℕ → ℂ) :
    ((∑ k ∈ range Q, ‖∑ i ∈ s, f i k‖^2 : ℝ) : ℂ) =
    ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ range Q, f i k * conj (f j k) := by
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ k ∈ range Q, ∑ i ∈ s, ∑ j ∈ s, f i k * conj (f j k) := by
      refine sum_congr rfl (fun k _ => ?_)
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
      exact sum_congr rfl fun _ _ => mul_sum _ _ _
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

/-- The coefficients can depend on the position and on an arbitrarily chosen
offset. Only their absolute bound enters. -/
theorem square (s : Finset α) (p : α → ℕ) (z : α → ℂ)
    (h : IsPrimitiveRoot ζ Q) (hq : 0 < Q) (hz : ∀ i ∈ s, ‖z i‖ ≤ 1)
    {M : ℕ} (hc : ∀ i ∈ s, (s.filter fun j => p i ≡ p j [MOD Q]).card ≤ M) :
    (∑ k ∈ range Q, ‖∑ i ∈ s, z i * (ζ^(p i))^k‖^2) ≤ (s.card:ℝ) * (M * (Q:ℝ)) := by
  let f := fun i k => z i * (ζ^(p i))^k
  have ha : 0 ≤ ∑ k ∈ range Q, ‖∑ i ∈ s, f i k‖^2 := by positivity
  have he := congrArg norm (sum_square (Q := Q) s f)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at he
  refine he.le.trans ((norm_sum_le _ _).trans ?_)
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro i hi
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ s, if p i ≡ p j [MOD Q] then (Q:ℝ) else 0 :=
      sum_le_sum (fun j hj => pair_sum h hq (hz i hi) (hz j hj))
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc i hi)) (by positivity)

end Empirical
