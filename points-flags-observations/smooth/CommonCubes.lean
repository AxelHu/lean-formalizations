import PairTest

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

/-! A single input point and its nested cubes. No independence
between the input measure and the prescribed local dimensions is used. -/
structure CommonCubes {X : Type} [MeasurableSpace X] (η : Measure X) (d : ℝ) where
  Q : ℕ → Set X
  full : Q 0 = univ
  measurable : ∀ k, MeasurableSet (Q k)
  nested : Antitone Q
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, η.real (Q k) ≤ Real.exp (-(d-ε)*k)

namespace CommonCubes
variable {X : Type} [MeasurableSpace X] {η : Measure X} [IsProbabilityMeasure η]
    {d : ℝ} (S : CommonCubes η d)

def shell (k : ℕ) : Set X := S.Q k \ S.Q (k+1)

omit [IsProbabilityMeasure η] in
theorem split {f : X → ℝ} (hf : Integrable f η) (m : ℕ) :
    ∫ y, f y ∂η = (∫ y in S.Q m, f y ∂η) +
      ∑ k ∈ Finset.range m, ∫ y in S.shell k, f y ∂η := by
  induction m with
  | zero => simp [S.full]
  | succ m h =>
    rw [Finset.sum_range_succ]
    unfold shell at *
    rw [setIntegral_diff (S.measurable (m+1)) hf.integrableOn
      (S.nested (Nat.le_succ m))]
    linarith

theorem shell_bound {f : X → ℝ} (hf : Integrable f η) {u : ℝ} (hu : 0 ≤ u)
    (k : ℕ) (h : ∀ y ∈ S.shell k, f y ≤ u) :
    ∫ y in S.shell k, f y ∂η ≤ η.real (S.Q k) * u := by
  refine (setIntegral_mono_on hf.integrableOn (integrable_const u)
    ((S.measurable k).diff (S.measurable (k+1))) h).trans ?_
  rw [setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (diff_subset)) hu

theorem uniform_small {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≤ m, η.real (S.Q k) ≤
      Real.exp (δ * m - (d-ε)*(k+1 : ℝ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (S.small _ he)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (|d-ε| * (N+1 : ℝ) / δ))] with m hm
  have h₀ := (div_le_iff₀' hd).mp hm
  intro k _
  by_cases hk : N ≤ k
  · refine (hN k hk).trans (Real.exp_le_exp.mpr ?_)
    have ht := mul_nonneg (abs_nonneg (d-ε)) (Nat.cast_nonneg (α := ℝ) N)
    linarith [le_abs_self (d-ε)]
  · have h₁ : (k : ℝ) ≤ N := by exact_mod_cast le_of_not_ge hk
    have h₂ := mul_le_mul (le_abs_self (d-ε)) (add_le_add h₁ (le_refl (1 : ℝ)))
      (by positivity) (abs_nonneg _)
    exact measureReal_le_one.trans (Real.one_le_exp_iff.mpr (by linarith))

end CommonCubes
end FlagRecovery.Smooth
