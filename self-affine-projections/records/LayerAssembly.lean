import LayerBound

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Response
open Finset

variable {ι β κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem powers_integrable (E : Finset ι) (z : ι → ℂ) {f : ι → Ω → ℝ}
    {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 2)
    (h0 : ∀ i ∈ E, Integrable (f i) μ)
    (h2 : ∀ i ∈ E, ∀ j ∈ E, Integrable (fun x => f i x * f j x) μ) :
    Integrable (fun x => ‖mix E z f x‖ ^ t) μ := by
  have h := mix_norm_integrable E z h0
  have h' := energy_integrable E z f h2
  refine (h.add h').mono'
    ((Real.continuous_rpow_const (show 0 ≤ t by linarith)).comp_aestronglyMeasurable
      h.aestronglyMeasurable) ?_
  apply ae_of_all
  intro x
  have hi := split_power (norm_nonneg (mix E z f x)) zero_lt_one ht ht'
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  simpa only [Pi.add_apply, Real.one_rpow, one_mul] using hi

theorem assemble (B : Finset κ) (g : κ → Ω → ℂ) {t : ℝ} (ht : 1 ≤ t)
    (hi : ∀ j ∈ B, Integrable (fun x => ‖g j x‖ ^ t) μ) :
    (∫ x, ‖∑ j ∈ B, g j x‖ ^ t ∂μ) ≤
      (B.card:ℝ) ^ (t-1) * ∑ j ∈ B, ∫ x, ‖g j x‖ ^ t ∂μ := by
  rw [← integral_finset_sum B hi, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ (fun _ => Real.rpow_nonneg (norm_nonneg _) _))
    ((integrable_finset_sum B hi).const_mul _) ?_
  apply ae_of_all
  intro x
  refine (Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le B (fun j => g j x))
    (show 0 ≤ t by linarith)).trans ?_
  exact Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg B ht (fun j _ => norm_nonneg _)

namespace Levels

variable [DecidableEq β] [DecidableEq κ]

/-- Finite form of the projected moment inequality. A class is specified
by a name and an arbitrary positive lower endpoint, so one may use any
dyadic decomposition of the worst charges. -/
theorem grouped (L : Levels ι β) (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) {z : ι → ℂ} {f : ι → Ω → ℝ} {A t : ℝ}
    (h0 : ∀ i ∈ s, Integrable (f i) μ)
    (h1 : ∀ i ∈ s, (∫ x, |f i x| ∂μ) ≤ A)
    (h2 : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => f i x * f j x) μ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ p i)
    (pair : ∀ i ∈ s, ∀ j ∈ s, ∃ k ≤ L.n, L.code k j = L.code k i ∧
       |∫ x, f i x * f j x ∂μ| ≤ L.fee k i)
    (hA : 0 ≤ A) (ht : 1 ≤ t) (ht' : t ≤ 2)
    (B : Finset κ) (g : ι → κ) (R : κ → ℝ) (hm : ∀ i ∈ s, g i ∈ B)
    (hR : ∀ b ∈ B, 0 < R b)
    (band : ∀ i ∈ s, R (g i) ≤ L.worst s p i ∧ L.worst s p i ≤ 2*R (g i)) :
    (∫ x, ‖mix s z f x‖ ^ t ∂μ) ≤ (B.card:ℝ) ^ (t-1) *
      ((A + 2*(L.n+1:ℝ)) *
      ∑ k ∈ range (L.n+1), ∑ i ∈ s, p i *
         (L.fee k i * L.weight s p k i) ^ (t-1)) := by
  let E := fun b => s.filter fun i => g i = b
  have he : ∀ b, E b ⊆ s := fun _ => filter_subset _ _
  have hs : ∀ x, mix s z f x = ∑ b ∈ B, mix (E b) z f x :=
    fun x => (sum_fiberwise_of_maps_to hm (fun i => z i * (f i x : ℂ))).symm
  have hi : ∀ b ∈ B, Integrable (fun x => ‖mix (E b) z f x‖ ^ t) μ := by
    intro b _
    exact powers_integrable _ _ ht ht' (fun i h => h0 i (he b h))
      (fun i h j hj => h2 i (he b h) j (he b hj))
  simp_rw [hs]
  refine (assemble B (fun b => mix (E b) z f) ht hi).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ b ∈ B, (A + 2*(L.n+1:ℝ)) *
        ∑ i ∈ E b, p i * L.worst s p i ^ (t-1) := by
      apply sum_le_sum
      intro b hb
      apply L.layer s p _ (he b) hp h0 h1 h2 hz pair hA (hR b hb) ht ht'
      intro i hi'
      obtain ⟨his, heq⟩ := mem_filter.mp hi'
      simpa only [heq] using band i his
    _ = (A + 2*(L.n+1:ℝ)) * ∑ i ∈ s, p i * L.worst s p i ^ (t-1) := by
      rw [← Finset.mul_sum]
      exact congrArg (fun x => (A + 2*(L.n+1:ℝ)) * x)
        (sum_fiberwise_of_maps_to hm (fun i => p i * L.worst s p i ^ (t-1)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (L.moment_tree s p hp) (by positivity)

end Levels
end Response
end FlagRecovery.Records
