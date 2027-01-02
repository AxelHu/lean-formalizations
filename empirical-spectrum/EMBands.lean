import EMCharacters

/-! # Exact coefficient gaps and convex combinations on separate frequency bands -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

def convolution (f z : ℤ → ℂ) (Q : ℤ) (I : Finset ℤ) (k : ℤ) :=
  ∑ l ∈ I, f (k-l*Q)*z l

/-- There is no spill of Fourier mass, even if the envelope has a jump. -/
theorem unchanged (f z : ℤ → ℂ) (Q D L k : ℤ) (I : Finset ℤ)
    (hQ : 0 ≤ Q) (hf : ∀ j, D < |j| → f j = 0) (hz : z 0 = 1)
    (h0 : 0 ∈ I) (hI : ∀ l ∈ I, |l| ≤ L)
    (hk : |k| < Q-D ∨ L*Q+D < |k|) :
    convolution f z Q I k = f k := by
  unfold convolution
  rw [sum_eq_single_of_mem 0 h0]
  · simp [hz]
  · intro l hl hn
    suffices h : D < |k-l*Q| by rw [hf _ h,zero_mul]
    by_contra! hd
    have hd' := abs_le.mp hd
    have h₁ := mul_le_mul_of_nonneg_right (hI l hl) hQ
    have h₂ := mul_le_mul_of_nonneg_right
      (show (1:ℤ) ≤ |l| by have := abs_pos.mpr hn; omega) hQ
    rw [← abs_of_nonneg hQ] at h₁ h₂
    rw [← abs_mul,abs_of_nonneg hQ] at h₁
    rw [← abs_mul,one_mul,abs_of_nonneg hQ] at h₂
    rcases hk with h|h
    · have := abs_lt.mp h
      rw [le_abs] at h₂
      omega
    · have := abs_le.mp h₁
      rw [lt_abs] at h
      omega

variable {α : Type*}

theorem separate (s : Finset α) (p : α → ℝ) (d : α → ℂ) {e : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (he : 0 ≤ e)
    (h : ∀ i ∈ s, d i ≠ 0 → p i ≤ e ∧ ‖d i‖ ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, d i ≠ 0 → d j ≠ 0 → j = i) :
    ‖∑ i ∈ s, (p i:ℂ)*d i‖ ≤ e := by
  by_cases hx : ∃ i ∈ s, d i ≠ 0
  · obtain ⟨i,hi,hn⟩ := hx
    obtain ⟨hcap,hd⟩ := h _ hi hn
    rw [sum_eq_single_of_mem i hi (fun j hj hji => by
      have : d j = 0 := Classical.byContradiction (fun he' => hji (hsep _ hi _ hj hn he'))
      rw [this,mul_zero])]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _ hi)]
    exact (mul_le_of_le_one_right (hp _ hi) hd).trans hcap
  · push Not at hx
    rw [sum_eq_zero (fun i hi => by rw [hx i hi,mul_zero]),norm_zero]
    exact he

end Empirical
