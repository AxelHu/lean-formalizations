import GridBudget

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


open Growth Cells Real

variable {ι : Type} {s : Finset ι} {T : ι → Grid α}
    {b : ι → ℕ → α → ℝ} {N : ℕ} {A V δ C β : ℝ}

theorem cover_mass (hE : MeasurableSet E) (he : μ E ≠ ⊤)
    (hm : ∀ j ∈ s, (T j).Marking μ E N δ C β (b j))
    (hn : ∀ᵐ x ∂μ, x ∈ E → A ≤ ∑ j ∈ s, ∑ i ∈ Finset.range N, b j i x) :
    μ.real E * A ≤ ∑ j ∈ s, ∑ i ∈ Finset.range N, ∫ x in E, b j i x ∂μ := by
  have hi (j : ι) (hj : j ∈ s) (i : ℕ) (hi : i ∈ Finset.range N) :
      Integrable (b j i) (μ.restrict E) :=
    (hm j hj).integrable i (Finset.mem_range.mp hi)
  have hg (j : ι) (hj : j ∈ s) :
      Integrable (fun x => ∑ i ∈ Finset.range N, b j i x) (μ.restrict E) :=
    integrable_finset_sum _ (hi j hj)
  have hs := setIntegral_mono_on_ae (integrableOn_const (C:=A) he)
    (integrable_finset_sum s hg) hE hn
  rw [setIntegral_const, smul_eq_mul, integral_finset_sum _ hg] at hs
  exact hs.trans_eq (Finset.sum_congr rfl (fun j hj =>
    integral_finset_sum _ (hi j hj)))

/-- Exponential estimate for an arbitrary event in a measurable space
seen by finitely many nested grids. The terminal depth and all choices
of local test, including the approximation cutoffs, are internal. -/
theorem measured_bound (hd : 0 < δ) (hd' : δ < 1) (hc : 0 < C) (hb : 0 < β) :
    ∃ c > (0 : ℝ), ∀ {α ι : Type} [MeasurableSpace α] {μ : Measure α}
        {E : Set α} {s : Finset ι} {T : ι → Grid α} {b : ι → ℕ → α → ℝ}
        {N : ℕ} {A V : ℝ},
      s.Nonempty → MeasurableSet E →
      (∀ j ∈ s, (T j).Valid μ) →
      (∀ j ∈ s, E ⊆ (T j).root) →
      (∀ j ∈ s, μ.real (T j).root = V) →
      (∀ j ∈ s, (T j).Marking μ E N δ C β (b j)) →
      (∀ᵐ x ∂μ, x ∈ E → A ≤ ∑ j ∈ s, ∑ i ∈ Finset.range N, b j i x) →
      μ.real E ≤ V * exp (-(c*A)/s.card) := by
  obtain ⟨a,M,ch⟩ := choose_constants hd hd' hc hb
  have hr := rate_pos ch.positive
  refine ⟨rate a * (δ/4), by positivity, ?_⟩
  intro α ι inst μ E s T b N A V hs he hv ht hr' hm hn
  obtain ⟨j,hj⟩ := hs
  have hp : 0 < V := (hv j hj).pos 0 _ (T j).full |>.trans_eq (hr' j hj)
  have hf := measure_ne_top_of_subset (ht j hj) (hv j hj).finite
  by_cases hE : 0 < μ.real E
  · have h₁ (k : ι) (hk : k ∈ s) :
        rate a * (δ/4) * (∑ i ∈ Finset.range N, ∫ x in E, b k i x ∂μ) ≤
          μ.real E * (-log (μ.real E / V)) := by
      have hc' := budget (hv k hk) he (ht k hk) hd hc hb ch (hm k hk)
      rwa [hr' k hk] at hc'
    have hh := Finset.sum_le_sum h₁
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hh
    have hm' := (mul_le_mul_of_nonneg_left (cover_mass he hf hm hn)
      (show 0 ≤ rate a * (δ/4) by positivity)).trans hh
    have hg : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr ⟨j,hj⟩
    rw [mul_comm, ← div_le_iff₀ hp, ← log_le_log_iff (div_pos hE hp) (exp_pos _), log_exp]
    apply (le_div_iff₀ hg).mpr
    apply (mul_le_mul_iff_right₀ hE).mp
    linarith
  · exact (not_lt.mp hE).trans (mul_nonneg hp.le (exp_pos _).le)

end Grid
end FlagRecovery.Density
