import InverseMoment

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

namespace Comparison

open Real Set

variable {α : Type} [MeasurableSpace α] {μ ν : Measure α} {g : α → ℝ} {F A : Set α}
    {M b a L t : ℝ}

theorem small_values (hf : ν F ≠ ⊤) (h0 : ∀ x, 0 ≤ g x) (hp : ∀ᵐ x ∂ν, x ∈ F → 0 < g x)
    (hi : IntegrableOn (fun x => g x ^ (-b)) F ν)
    (hv : (∫ x in F, g x ^ (-b) ∂ν) ≤ M)
    (hb : 0 < b) (ha : A ⊆ F) (hm : MeasurableSet A)
    (hu : ∀ x ∈ A, g x < t) (ht : 0 < t) :
    ν.real A ≤ M * t^b := by
  have hs := setIntegral_mono_on_ae
    (integrableOn_const (C:=t ^ (-b)) (measure_ne_top_of_subset ha hf))
    (hi.mono_set ha) hm (by
      filter_upwards [hp] with x hx
      intro h'
      exact rpow_le_rpow_of_nonpos (hx (ha h')) (hu x h').le (neg_nonpos.mpr hb.le))
  have hpos : 0 ≤ᵐ[ν.restrict F] fun x => g x ^ (-b) :=
    Eventually.of_forall (fun x => Real.rpow_nonneg (h0 x) _)
  have he := setIntegral_mono_set hi hpos (Eventually.of_forall (fun _ h => ha h))
  have ht' := hs.trans (he.trans hv)
  rw [setIntegral_const,smul_eq_mul,rpow_neg ht.le,← div_eq_mul_inv] at ht'
  exact (div_le_iff₀ (rpow_pos_of_pos ht b)).mp ht'

theorem large_values (hf : μ F ≠ ⊤) (hp : ∀ x, 0 ≤ g x)
    (hi : IntegrableOn g F μ)
    {B : Set α} (ha : A ⊆ F) (hs : B ⊆ A) (hm : MeasurableSet B)
    (hu : ∀ x ∈ B, t ≤ g x) (ht : 0 < t) :
    μ.real B ≤ (∫ x in A, g x ∂μ) / t := by
  have hl := setIntegral_mono_on
    (integrableOn_const (C:=t) (measure_ne_top_of_subset (hs.trans ha) hf))
    (hi.mono_set (hs.trans ha)) hm hu
  have he := setIntegral_mono_set (hi.mono_set ha)
    (Eventually.of_forall hp)
    (Eventually.of_forall (fun _ h => hs h))
  apply (le_div_iff₀ ht).mpr
  rw [setIntegral_const,smul_eq_mul] at hl
  exact hl.trans he

end Comparison
end FlagRecovery.Density
