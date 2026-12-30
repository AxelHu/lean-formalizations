import PositiveDensity
import LayerIntegral

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

namespace Layers
open Real
open scoped Classical

variable {α : Type} [MeasurableSpace α] {F : Set α} {μ : Measure α}
  {g : α → ℝ} {K C c b : ℝ} {n m : ℕ} {x : α}

def majorant (K b c C : ℝ) :=
  C * exp (K*b) * (1 - exp (K*b-c))⁻¹

/-- An exponential tail below the exponential thresholds yields
strict positivity and a uniform integral for every b below c/K. -/
theorem inverse_moment (hf : MeasurableSet F) (hf' : μ F ≠ ⊤)
    (hg : Measurable g) (hv : μ.real F ≤ C) (hc : 0 < c) (hk : 0 < K)
    (ht : ∀ n : ℕ, μ.real (low F g K n) ≤ C * exp (-(n*c))) (hb : 0 < b)
    (hs : K*b < c) :
    (∀ᵐ x ∂μ, x ∈ F → 0 < g x) ∧
    IntegrableOn (fun x => g x ^ (-b)) F μ ∧
    (∫ x in F, g x ^ (-b) ∂μ) ≤ majorant K b c C := by
  let S := shell F g K
  let f := fun x => g x ^ (-b)
  have hp := positive hf' hc ht
  have he : F =ᵐ[μ] ⋃ n, S n := ae_parts hk hp
  have hi (n : ℕ) : IntegrableOn f (S n) μ := local_integrable hf hf' hg hb
  have ha (n : ℕ) : (∫ x in S n, ‖f x‖ ∂μ) ≤ C * exp (K*b) * exp (K*b-c)^n :=
    local_integral hf' hb (volume hf' hv ht)
  have hlt : exp (K*b-c) < 1 := exp_lt_one_iff.mpr (sub_neg.mpr hs)
  have ht' := (summable_geometric_of_lt_one (exp_pos _).le hlt).mul_left (C * exp (K*b))
  have hsum : Summable (fun n => ∫ x in S n, ‖f x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ha ht'
  have hu := integrableOn_iUnion_of_summable_integral_norm hi hsum
  refine ⟨hp,hu.mono_set_ae he.le,?_⟩
  change (∫ x in F, f x ∂μ) ≤ _
  rw [setIntegral_congr_set he]
  have hm (n : ℕ) : MeasurableSet (S n) := shell_meas hf hg
  refine (integral_mono hu hu.norm (fun _ => Real.le_norm_self _)).trans ?_
  rw [integral_iUnion hm (separate hk) hu.norm]
  have hq := Summable.tsum_le_tsum ha hsum ht'
  rw [tsum_mul_left,tsum_geometric_of_lt_one (exp_pos _).le hlt] at hq
  exact hq

end Layers
end FlagRecovery.Density
