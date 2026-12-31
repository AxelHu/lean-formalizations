import Forecasts.Marks

/-! # Information cost of a finite list on a retained set -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace MeshCounts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular
open Forecasts

section List

variable {Ω U V W Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [Countable U] [Countable V] [Countable W]
    {Q : Ω → U} {R : Ω → V} {S : Ω → W} {ρ : Measure Ω}
    {B : Set Ω} {x : Ω} {t c : ℝ}

/-- For each coarse value there is a small list on the retained set.
Measurability of the lists is immaterial. -/
def Choices (B : Set Ω) (R : Ω → V) (Q : Ω → U) (c : ℝ) :=
  ∀ r : V, ∃ s : Finset U, (s.card:ℝ) ≤ exp c ∧ ∀ x ∈ B, R x = r → Q x ∈ s

omit [MeasurableSpace U] [MeasurableSpace V] [MeasurableSingletonClass U]
    [MeasurableSingletonClass V] [Countable V] [Countable U] in
lemma gross (ρ : Measure Ω) (R : Ω → V) (s : Finset U) (v : V) :
    (∑' u : U, if u ∈ s then cell ρ R v else 0) = s.card * cell ρ R v := by
  rw [tsum_eq_sum (s := s) (fun u hu ↦ if_neg hu)]
  rw [Finset.sum_congr rfl (g := fun _ ↦ cell ρ R v) (fun u hu ↦ if_pos hu)]
  rw [Finset.sum_const,nsmul_eq_mul]

omit [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem costs [IsProbabilityMeasure ρ] (hR : Measurable R) (h : Choices B R Q c) (t : ℝ) :
    ρ {x | x ∈ B ∧ cell ρ (pair R Q) (pair R Q x) <
      mass (-(t+c)) * cell ρ R (R x)} ≤ mass (-t) := by
  choose S hS hs using h
  let w (b : V × U) := if b.2 ∈ S b.1 then cell ρ R b.1 else 0
  have hw : ∑' b, w b ≤ mass c := by
    rw [show (∑' b, w b) = ∑' v, ∑' u, w (v,u) from ENNReal.tsum_prod (f := fun v u ↦ w (v,u))]
    have hl (v : V) : ∑' u, w (v,u) ≤ mass c * cell ρ R v := by
      refine (gross ρ R (S v) v).trans_le (mul_le_mul_left ?_ _)
      exact (ENNReal.ofReal_natCast _).symm.trans_le (ENNReal.ofReal_le_ofReal (hS v))
    refine (ENNReal.tsum_le_tsum hl).trans_eq ?_
    rw [ENNReal.tsum_mul_left,cellwise ρ hR,measure_univ,mul_one]
  refine le_trans (measure_mono ?_) (le_trans
    (Readings.overcharge ρ (pair R Q) B w (mass (-(t+c))))
    ((mul_le_mul_right hw _).trans_eq ?_))
  · rintro x ⟨hx,hh⟩
    refine ⟨hx,lt_of_le_of_lt (b := cell ρ (pair R Q) (pair R Q x)) ?_ ?_⟩
    · exact measure_mono (inter_subset_right)
    · simpa only [w,pair,if_pos (hs _ x hx rfl)] using hh
  rw [mass_mul,show -(t+c)+c = -t by ring]

end List

section Conditional

variable {Ω U V W Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSingletonClass U] [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [Countable U] [Countable V] [Countable W]
    {Q : Ω → U} {R : Ω → V} {S : Ω → W} {ρ : Measure Ω}
    {B : Set Ω} {x : Ω} {t c : ℝ}

omit [MeasurableSpace U] [MeasurableSpace V] [MeasurableSingletonClass U]
    [MeasurableSingletonClass V] [Countable U] [Countable V] in
lemma log_cost [IsProbabilityMeasure ρ] (h : seen ρ (pair R Q) x)
    (hp : mass (-(t+c)) * cell ρ R (R x) ≤ cell ρ (pair R Q) (pair R Q x)) :
    extra ρ R Q x ≤ c+t := by
  rw [← rewrite_cell _ _ _ h.coarse,← rewrite_cell _ _ _ h,mass_mul] at hp
  have he := ENNReal.toReal_mono (by simp [mass]) hp
  simp only [mass,ENNReal.toReal_ofReal (exp_pos _).le,exp_le_exp] at he
  unfold extra
  linarith only [he]

omit [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem spent [IsProbabilityMeasure ρ] (hr : Measurable R) (h : Choices B R Q c) (t : ℝ) :
    ρ {x | x ∈ B ∧ ¬extra ρ R Q x ≤ c+t} ≤ mass (-t) := by
  refine le_trans (measure_mono_ae ?_) (costs (ρ := ρ) hr h t)
  filter_upwards [positive ρ (pair R Q)] with x hx
  exact fun h' ↦ ⟨h'.1,lt_of_not_ge fun he ↦ h'.2 (log_cost hx he)⟩

end Conditional

end MeshCounts
end
