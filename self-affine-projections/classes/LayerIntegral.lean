import DensityLayers

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

namespace Layers
open Real
open scoped Classical

variable {α : Type} [MeasurableSpace α] {F : Set α} {μ : Measure α}
  {g : α → ℝ} {K C c b : ℝ} {n m : ℕ} {x : α}

omit [MeasurableSpace α] in
theorem shell_norm (hb : 0 < b) (hx : x ∈ shell F g K n) :
    ‖g x ^ (-b)‖ ≤ exp (((n:ℝ)+1)*K*b) := by
  have hp : 0 < g x := (exp_pos _).trans_le hx.2.1
  rw [Real.norm_of_nonneg (rpow_nonneg hp.le _)]
  have he := rpow_le_rpow_of_nonpos (exp_pos _) hx.2.1 (neg_nonpos.mpr hb.le)
  rwa [← exp_mul,neg_mul_neg] at he

theorem local_integrable (hf : MeasurableSet F) (hf' : μ F ≠ ⊤)
    (hg : Measurable g) (hb : 0 < b) :
    IntegrableOn (fun x => g x ^ (-b)) (shell F g K n) μ := by
  have hs : shell F g K n ⊆ F := fun _ hx => hx.1
  apply Measure.integrableOn_of_bounded (measure_ne_top_of_subset hs hf')
    (hg.pow_const (-b)).aestronglyMeasurable (M:=exp (((n:ℝ)+1)*K*b))
  exact (ae_restrict_mem (shell_meas hf hg)).mono (fun _ hx => shell_norm hb hx)

theorem local_integral (hf : μ F ≠ ⊤) (hb : 0 < b)
    (hv : μ.real (shell F g K n) ≤ C * exp (-(n*c))) :
    (∫ x in shell F g K n, ‖g x ^ (-b)‖ ∂μ) ≤
      C * exp (K*b) * exp (K*b-c)^n := by
  have hs : shell F g K n ⊆ F := fun _ hx => hx.1
  have hlt := (measure_ne_top_of_subset hs hf).lt_top
  have h₁ := norm_setIntegral_le_of_norm_le_const
    (f:=fun x => ‖g x ^ (-b)‖) hlt
    (C:=exp (((n:ℝ)+1)*K*b)) (fun _ hx => by rw [norm_norm]; exact shell_norm hb hx)
  have h₂ := mul_le_mul_of_nonneg_left hv (exp_pos (((n:ℝ)+1)*K*b)).le
  refine le_trans (le_trans (Real.le_norm_self _) h₁) (le_trans h₂ ?_)
  rw [← exp_nat_mul, mul_assoc C, ← exp_add]
  rw [mul_left_comm, ← exp_add]
  apply le_of_eq
  congr 2
  ring

end Layers
end FlagRecovery.Density
