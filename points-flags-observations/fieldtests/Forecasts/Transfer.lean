import Forecasts.Histories
import Forecasts.Density

/-! # Restoring the coarser law of the next letter -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Forecasts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular

section Conditional

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}

theorem history_law (D : Record μ v T a) (n : ℕ)
    {H : History Y A n × A → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x, H (past v a T n x,a (T^[n] x)) ∂μ) =
    ∫⁻ x, ∫⁻ b, H (past v a T n x,b) ∂posterior μ v a (v (T^[n] x)) ∂μ := by
  have hm : Measurable (fun z : History Y A n × Ω ↦ H (z.1,a z.2)) :=
    hH.comp (measurable_fst.prodMk (D.letter.comp measurable_snd))
  refine (fresh_tail D n hm).trans (lintegral_congr_ae ?_)
  have hμ : MeasurePreserving T μ μ := ⟨D.shift,D.stationary⟩
  have hp := posterior_map (μ := μ) D.observable measurable_id D.letter
  filter_upwards [(hμ.iterate n).quasiMeasurePreserving.ae
    (ae_of_ae_map D.observable.aemeasurable hp)] with x hx
  change posterior μ v a (v (T^[n] x)) = _ at hx
  rw [Kernel.map_apply _ D.letter] at hx
  rw [hx]
  exact (lintegral_map (f := fun b ↦ H (past v a T n x,b))
    (hH.comp (measurable_const.prodMk measurable_id)) D.letter).symm

end Conditional

section Transfer

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}

def roll (D : Record μ v T a) (n : ℕ) (H : History Y A (n+1) → ℝ≥0∞)
    (r : History Y A n) :=
  ∫⁻ b, H (extend r b) ∂posterior μ v a (current D n r)

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y] in
lemma roll_m (D : Record μ v T a) {H : History Y A (i+1) → ℝ≥0∞} (hh : Measurable H) :
    Measurable (roll D i H) := by
  let K := (posterior μ v a).comap (current D i) (current_m D i)
  exact Measurable.lintegral_kernel_prod_right' (κ := K)
    (hh.comp (extend_m measurable_fst measurable_snd))

lemma base_step (D : Record μ v T a) {H : History Y A (i+1) → ℝ≥0∞} (hh : Measurable H)
    {B : History Y A i → ℝ≥0∞} (hb : Measurable B) :
    (∫⁻ x, B (past v a T i x) * H (past v a T (i+1) x) ∂μ) =
    ∫⁻ x, B (past v a T i x) * roll D i H (past v a T i x) ∂μ := by
  let F (z : History Y A i × A) := B z.1 * H (extend z.1 z.2)
  have hf : Measurable F :=
    (hb.comp measurable_fst).mul (hh.comp (extend_m measurable_fst measurable_snd))
  simp_rw [past_succ]
  refine (history_law D i hf).trans (lintegral_congr_ae ?_)
  filter_upwards [state D i] with x hx
  let r := past v a T i x
  have hm : Measurable (fun b ↦ H (extend r b)) :=
    hh.comp (extend_m measurable_const measurable_id)
  rw [← hx]
  exact lintegral_const_mul (B r) hm

end Transfer

section Shift

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {z : Ω → Z} {s : ℝ}

def forget (r : History (Y × Z) A i) : History Y A i := (r.1.1,r.2)

omit [StandardBorelSpace Y] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Z] in
lemma forget_m : Measurable (forget (Y := Y) (Z := Z) (A := A) (i := i)) :=
  measurable_fst.fst.prodMk measurable_snd

theorem change_one (D : Record μ v T a) (E : Record μ (pair v z) T a)
    (hi : info μ v z a ≠ ∞) {H : History Y A (i+1) → ℝ≥0∞} (hh : Measurable H)
    {B : History (Y × Z) A i → ℝ≥0∞} (hb : Measurable B) :
    (∫⁻ x, B (past (pair v z) a T i x) *
      (mass (-reading μ v z a (T^[i] x)) * H (past v a T (i+1) x)) ∂μ) ≤
    ∫⁻ x, B (past (pair v z) a T i x) * roll D i H (past v a T i x) ∂μ := by
  let F (r : History (Y × Z) A i × A) := B r.1 *
    (mass (-step μ v z a (current E i r.1,r.2)) * H (extend (forget r.1) r.2))
  have hm : Measurable (step μ v z a) := measurable_llr ..
  have hf : Measurable F := (hb.comp measurable_fst).mul
    (((hm.comp (((current_m E i).comp measurable_fst).prodMk measurable_snd)).neg.exp.ennreal_ofReal).mul
      (hh.comp (extend_m (forget_m.comp measurable_fst) measurable_snd)))
  have hμ : MeasurePreserving T μ μ := ⟨D.shift,D.stationary⟩
  have h := conditional D.observable E.observable.snd D.letter hi
  refine le_trans (le_of_eq ?_) ((history_law E i hf).le.trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [state E i] with x hx
    rw [past_succ]
    simp only [F,hx]
    rfl
  refine lintegral_mono_ae ?_
  filter_upwards [(hμ.iterate i).quasiMeasurePreserving.ae
    (ae_of_ae_map E.observable.aemeasurable h),state D i,state E i] with x hx hy hz
  let r := past v a T i x
  have hm' : Measurable (fun b ↦ H (extend r b)) :=
    hh.comp (extend_m measurable_const measurable_id)
  have hs : Measurable (fun b ↦ mass (-step μ v z a (pair v z (T^[i] x),b))) :=
    (hm.comp (measurable_const.prodMk measurable_id)).neg.exp.ennreal_ofReal
  simp only [F,hz,roll,hy]
  exact le_trans (lintegral_const_mul _ (hs.mul hm')).le
    (mul_le_mul_right (hx _ hm') _)

end Shift

end Forecasts
end
