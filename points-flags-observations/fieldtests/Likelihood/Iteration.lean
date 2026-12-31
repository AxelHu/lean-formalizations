import Likelihood.Letters

/-! # A one-sided change of law along arbitrary measurable updates -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Likelihood
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u

section Weight

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {m : ℕ}

def weight (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) (n : ℕ)
    (w : ℕ → A) := ENNReal.ofReal (exp (-score (tailSeq 1) (logStep p v) n w))

lemma score_m (p : Measure A) [IsProbabilityMeasure p] (hv : Measurable v) (n : ℕ) :
    Measurable (score (tailSeq 1) (logStep p v) n) :=
  Finset.measurable_sum _ (fun i _ ↦
    (((one_m p v).comp (read_m hv)).comp ((measurable_tailSeq 1).iterate i)))

lemma weight_m (p : Measure A) [IsProbabilityMeasure p] (hv : Measurable v) (n : ℕ) :
    Measurable (weight p v n) := (score_m p hv n).neg.exp.ennreal_ofReal

lemma weight_shift (a : A) (w : ℕ → A) :
    weight p v (n+1) (prepend a w) =
      weight p v n w * discount p v (a,v (prepend a w)) := by
  simp only [weight,score_succ,neg_add,Real.exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  rw [mul_comm]
  rfl

def charge (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) (U : A × Y → Y)
    (H : (Fin (n+1) → A) × Y → ℝ≥0∞) (z : (Fin n → A) × A × Y) :=
  discount p v (z.2.1,U z.2) * H (appendLetter z.1 z.2.1,U z.2)

lemma charge_m (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (hU : Measurable U) {H : (Fin (n+1) → A) × Y → ℝ≥0∞} (hh : Measurable H) :
    Measurable (charge p v U H) :=
  ((discount_m p v).comp (((measurable_fst.comp measurable_snd).prodMk
    (hU.comp measurable_snd)))).mul (hh.comp
      (((append_m n).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (hU.comp measurable_snd)))

end Weight

section Trade

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {m : ℕ}

theorem insert_head (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    {H : (Fin (n+1) → A) × Y → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ w, weight p v (n+1) w * H (takeWord (n+1) w,v w) ∂iid p) =
      ∫⁻ a, ∫⁻ w, weight p v n w * charge p v U H (takeWord n w,a,v w) ∂iid p ∂p := by
  let F := fun w ↦ weight p v (n+1) w * H (takeWord (n+1) w,v w)
  have hf : Measurable F :=
    (weight_m p hv _).mul (hh.comp ((measurable_takeWord _).prodMk hv))
  let G := fun t : A × (ℕ → A) ↦
    weight p v n t.2 * charge p v U H (takeWord n t.2,t.1,v t.2)
  have hg : Measurable G := ((weight_m p hv _).comp measurable_snd).mul
    ((charge_m p v hU hh).comp (((measurable_takeWord _).comp measurable_snd).prodMk
      (measurable_fst.prodMk (hv.comp measurable_snd))))
  rw [← (prep_law p).lintegral_comp hf,← lintegral_prod G hg.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [prep_point he] with z hz
  simp only [F,G,charge,weight_shift,hz,append_eq,mul_assoc]

theorem delete_head (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (ha : (iid p).map (read v) ≪ p.prod ((iid p).map v))
    {H : (Fin (n+1) → A) × Y → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ a, ∫⁻ t, charge p v U H (t.1,a,t.2) ∂(wordsLaw p n).prod ((iid p).map v) ∂p) ≤
      ∫⁻ t, H t ∂(wordsLaw p (n+1)).prod ((iid p).map v) := by
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hv.aemeasurable
  rw [order (charge_m p v hU hh),← refill p hh]
  apply lintegral_mono
  intro w
  have hm : Measurable (fun z : A × Y ↦ H (appendLetter w z.1,z.2)) :=
    hh.comp (((append_m n).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  exact step hv hU he ha hm

end Trade

section PathTilt

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {m : ℕ}

lemma empty (p : Measure A) [IsProbabilityMeasure p] (hv : Measurable v)
    {H : (Fin 0 → A) × Y → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ w, weight p v 0 w * H (takeWord 0 w,v w) ∂iid p) =
      ∫⁻ t, H t ∂(wordsLaw p 0).prod ((iid p).map v) := by
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hv.aemeasurable
  rw [lintegral_prod_symm _ hh.aemeasurable,
    lintegral_map hh.lintegral_prod_left' hv]
  apply lintegral_congr
  intro w
  have h (z : Fin 0 → A) : H (z,v w) = H (takeWord 0 w,v w) := by
    rw [Subsingleton.elim z (takeWord 0 w)]
  rw [lintegral_congr_ae (show (fun z ↦ H (z,v w)) =ᵐ[wordsLaw p 0]
    (fun _ ↦ H (takeWord 0 w,v w)) from ae_of_all _ h)]
  simp only [weight,score,Finset.range_zero,Finset.sum_empty,neg_zero,exp_zero,
    ENNReal.ofReal_one,one_mul,lintegral_const,measure_univ,mul_one]

/-- Tilt on paths first. The state update may lose information, and
the earlier values of v need not be recoverable from the terminal reading. -/
theorem tilt (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (ha : (iid p).map (read v) ≪ p.prod ((iid p).map v)) (n : ℕ)
    {H : (Fin n → A) × Y → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ w, weight p v n w * H (takeWord n w,v w) ∂iid p) ≤
      ∫⁻ t, H t ∂(wordsLaw p n).prod ((iid p).map v) := by
  induction n with
  | zero => exact (empty p hv hh).le
  | succ n ih =>
    rw [insert_head hv hU he hh]
    apply le_trans _ (delete_head hv hU he ha hh)
    apply lintegral_mono
    intro a
    have hm : Measurable (fun x : (Fin n → A) × Y ↦ charge p v U H (x.1,a,x.2)) :=
      (charge_m p v hU hh).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact ih hm

end PathTilt

end Likelihood
end
