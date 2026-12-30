import FailureCost

/-! The list in the parent uses a different threshold. Here starts
are all counted at a fixed index k, and a window can be used up to
its length in the sum. -/

noncomputable section
namespace FlagRecovery.Cap
open Real Finset

variable {A S D : Type*} [DecidableEq S] [Fintype D]
    {V W : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (W a)]

theorem reuse (s : Finset A) (window : A → Finset S) (source : S → ℝ)
    (sp : ∀ z, 0 ≤ source z) (b : ℕ)
    (count : ∀ z, (s.filter fun a => z ∈ window a).card ≤ b) :
    ∑ a ∈ s, ∑ z ∈ window a, source z ≤
      b * ∑ z ∈ s.biUnion window, source z := by
  classical
  let v := s.biUnion window
  have row (a : A) (ha : a ∈ s) :
      ∑ z ∈ window a, source z = ∑ z ∈ v, if z ∈ window a then source z else 0 := by
    rw [← sum_filter]
    suffices v.filter (fun z => z ∈ window a) = window a by rw [this]
    ext z
    rw [mem_filter]
    exact ⟨And.right,fun hz => ⟨mem_biUnion.mpr ⟨a,ha,hz⟩,hz⟩⟩
  rw [sum_congr rfl row, sum_comm, mul_sum]
  apply sum_le_sum
  intro z _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count z)) (sp z)

theorem parent_failures (cost : A → ℝ) (window : A → Finset S)
    (source : S → ℝ) (sp : ∀ z, 0 ≤ source z)
    (s : Finset A) (T : ∀ a, Tree (V a) D (W a))
    (pred : ∀ a, V a → D) (E : ∀ a, Finset (W a)) (f m : A → ℝ)
    {t M : ℝ} (tp : 0 ≤ t) (big : 0 ≤ M)
    (mp : ∀ a ∈ s, 0 ≤ m a)
    (small : ∀ a ∈ s, ∀ x ∈ E a, (T a).q x ≤ exp (-f a))
    (noise : ∀ a ∈ s, 2 * ((∑ u, (T a).w u) * (Fintype.card D * exp (-t))) ≤
      f a * (∑ x ∈ E a, (T a).q x))
    (payment : ∀ a ∈ s, cost a ≤ M * (m a * (f a * ∑ x ∈ E a, (T a).q x)))
    (supply : ∀ a ∈ s,
      m a * missed univ (T a).p (T a).w (pred a) ≤ ∑ z ∈ window a, source z)
    (b : ℕ) (count : ∀ z, (s.filter fun a => z ∈ window a).card ≤ b) :
    ∑ a ∈ s, cost a ≤
      M * (2*t) * (b * ∑ z ∈ s.biUnion window, source z) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (reuse s window source sp b count) (by positivity : 0 ≤ M * (2*t)))
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  have h := ((T a).light _ _ (small a ha)).trans
    ((T a).expensive (pred a) _ (small a ha) (noise a ha))
  refine (payment a ha).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ big
  refine (mul_le_mul_of_nonneg_left h (mp a ha)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (supply a ha) (by positivity)

end FlagRecovery.Cap
