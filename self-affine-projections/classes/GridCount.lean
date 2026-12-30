import MarkedLevels

noncomputable section
namespace FlagRecovery.Density
open Finset

namespace Cells
open Growth Real
variable {Ω ι : Type*} {s : Finset Ω} {G : Finset ι} {T : ι → Tree Ω}
  {p q : Ω → ℝ} {X : ι → Ω → ℕ → ℝ}
  {L : ℕ} {a δ N : ℝ} {mark : ι → ℕ → Ω → ℝ}

/-- Integrate over the event after summing the charges in each grid. -/
theorem cover_charge (ha : 0 < a) (hd : 0 < δ)
    (root : ∀ j ∈ G, (T j).root = s)
    (law : ∀ j ∈ G, Law (T j) p q (X j))
    (hm : ∀ j ∈ G, ∀ i < L, ∀ x ∈ s, mark j i x ≤ 1)
    (ht : ∀ j ∈ G, ∀ i < L, ∀ Q ∈ (T j).levels i,
       ∀ x ∈ Q, 0 < mark j i x → 0 < q x → Nonempty (Test (T j) p q a δ L i Q))
    (hn : ∀ x ∈ s, 0 < q x → N ≤ ∑ j ∈ G, ∑ i ∈ range L, mark j i x)
    (hG : G.Nonempty) :
    (rate a * (δ/4)) * ((∑ x ∈ s, q x) * N) ≤
       G.card * ((∑ x ∈ s, q x) * (-log ((∑ x ∈ s, q x)/(∑ x ∈ s, p x)))) := by
  have h₁ (j : ι) (hj : j ∈ G) :
      rate a * (δ/4) * (∑ x ∈ s, q x * ∑ i ∈ range L, mark j i x) ≤
        (∑ x ∈ s, q x) * (-log ((∑ y ∈ s, q y)/(∑ y ∈ s, p y))) := by
    have he := (law j hj).paid ha hd
      (by simpa [root j hj] using hm j hj) (ht j hj)
    simpa only [root j hj] using he
  have hs := sum_le_sum h₁
  rw [sum_const, nsmul_eq_mul, ← mul_sum, sum_comm] at hs
  obtain ⟨j,hj⟩ := hG
  have hr := rate_pos ha
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  have hp := (law j hj).event x (by rwa [root j hj])
  obtain hz|hp := hp.eq_or_lt
  · simp [←hz]
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hn x hx hp) hp.le

/-- Exponential volume bound for a finite family of filtrations. Ambient
and event weights may have arbitrary common normalization. -/
theorem tree_estimate (ha : 0 < a) (hd : 0 < δ)
    (root : ∀ j ∈ G, (T j).root = s)
    (law : ∀ j ∈ G, Law (T j) p q (X j))
    (hm : ∀ j ∈ G, ∀ i < L, ∀ x ∈ s, mark j i x ≤ 1)
    (ht : ∀ j ∈ G, ∀ i < L, ∀ Q ∈ (T j).levels i,
       ∀ x ∈ Q, 0 < mark j i x → 0 < q x → Nonempty (Test (T j) p q a δ L i Q))
    (hn : ∀ x ∈ s, 0 < q x → N ≤ ∑ j ∈ G, ∑ i ∈ range L, mark j i x)
    (hG : G.Nonempty) (hp : 0 < ∑ x ∈ s, p x) :
    ∑ x ∈ s, q x ≤ (∑ x ∈ s, p x) * exp (-(rate a * (δ/4) * N) / G.card) := by
  by_cases he : 0 < ∑ x ∈ s, q x
  · have hs := cover_charge ha hd root law hm ht hn hG
    rw [mul_comm, ← div_le_iff₀ hp, ← log_le_log_iff (div_pos he hp) (exp_pos _), log_exp]
    have hG' : (0:ℝ) < G.card := by exact_mod_cast card_pos.mpr hG
    apply (le_div_iff₀ hG').mpr
    apply (mul_le_mul_iff_right₀ he).mp
    linarith
  · exact (not_lt.mp he).trans (mul_nonneg hp.le (exp_pos _).le)

end Cells
end FlagRecovery.Density
