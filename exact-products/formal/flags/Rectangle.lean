import Convolution

/-! From rectangles to Fourier energy. A finite family suffices to test
a list. There is no bound on the location or total number of the cells. -/

noncomputable section
namespace FlagRecovery.Energy
open Set MeasureTheory Real Filter Function

variable {S I : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]

structure Rectangles (X Y : S → ℝ) (l : Finset I) (C : I → Set S) : Prop where
  meas : ∀ k ∈ l, MeasurableSet (C k)
  unique : ∀ k ∈ l, ∀ j ∈ l, ∀ x ∈ C k, x ∈ C j → k = j
  small : ∀ k ∈ l, ∀ x ∈ C k, ∀ y ∈ C k,
    |X x - X y| ≤ 1 ∧ |Y x - Y y| ≤ 1

abbrev Frequencies := Sample × Sample
abbrev freqLaw : Measure Frequencies := samples.prod samples

theorem collision {X Y : S → ℝ} (hx : Measurable X) (hy : Measurable Y)
    {l : Finset I} {C : I → Set S} (cells : Rectangles X Y l C) :
    ∑ k ∈ l, μ.real (C k) ^ 2 ≤
      4 * ∫ w, square μ (phase X Y w.1 w.2) ∂freqLaw := by
  let φ := fun w : Frequencies => phase X Y w.1 w.2
  let H := uncurry (kernel freqLaw φ)
  have hi : Integrable H (μ.prod μ) := (int_cos (phase_meas hx hy)).integral_prod_right
  have eq (z : S × S) :
      H z = taper (X z.1 - X z.2) * taper (Y z.1 - Y z.2) := two_kernel z.1 z.2
  let test (k : I) := (C k ×ˢ C k).indicator (fun _ => (1:ℝ))
  have ic (k) (hk : k ∈ l) : Integrable (test k) (μ.prod μ) :=
    (integrable_const _).indicator ((cells.meas k hk).prod (cells.meas k hk))
  have value (k) (hk : k ∈ l) : (∫ z, test k z ∂μ.prod μ) = μ.real (C k) ^ 2 := by
    unfold test
    rw [integral_indicator_const _ ((cells.meas k hk).prod (cells.meas k hk)),
        measureReal_prod_prod, smul_eq_mul, mul_one, sq]
  have pt (z : S × S) : (∑ k ∈ l, test k z) ≤ 4 * H z := by
    rw [eq z]
    by_cases h : ∃ j ∈ l, z ∈ C j ×ˢ C j
    · obtain ⟨j,hj,hz⟩ := h
      rw [Finset.sum_eq_single_of_mem j hj]
      · unfold test
        rw [indicator_of_mem hz]
        obtain ⟨a,b⟩ := cells.small j hj z.1 hz.1 z.2 hz.2
        have h0 := mul_le_mul (taper_lower a) (taper_lower b) (by norm_num) (taper_nonneg _)
        linarith
      · intro k hk ne
        have hn : z ∉ C k ×ˢ C k := fun hz' => ne (cells.unique k hk j hj z.1 hz'.1 hz.1)
        exact indicator_of_notMem hn _
    · rw [Finset.sum_eq_zero (fun k hk =>
        show test k z = 0 from indicator_of_notMem (fun hz => h ⟨k,hk,hz⟩) _)]
      exact mul_nonneg (by norm_num) (mul_nonneg (taper_nonneg _) (taper_nonneg _))
  have est := integral_mono (integrable_finset_sum l ic) (hi.const_mul (4:ℝ)) pt
  rw [integral_finset_sum _ ic, integral_const_mul, integral_prod H hi] at est
  rw [expand (phase_meas hx hy), ← Finset.sum_congr rfl value]
  exact est

end FlagRecovery.Energy
