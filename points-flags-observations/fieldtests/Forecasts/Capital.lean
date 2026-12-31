import Forecasts.Histories
import Forecasts.Predictions

/-! # Predictable scores on an arbitrary interval -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Forecasts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular

section Fair

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}

/-- A conditional inequality on every specified history, using the current
record reconstructed from that history. -/
def Safe (D : Record μ v T a) (i : ℕ) (g : History Y A i × A → ℝ) : Prop :=
  ∀ r, (∫⁻ b, mass (g (r,b)) ∂posterior μ v a (current D i r)) ≤ 1

theorem pay (D : Record μ v T a) {g : History Y A i × A → ℝ} (hg : Measurable g)
    (hs : Safe D i g) {H : History Y A i → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ x, H (past v a T i x) * mass (g (past v a T i x,a (T^[i] x))) ∂μ) ≤
      ∫⁻ x, H (past v a T i x) ∂μ := by
  let F (z : History Y A i × Ω) := H z.1 * mass (g (z.1,a z.2))
  have hm : Measurable F := (hh.comp measurable_fst).mul
    ((hg.comp (measurable_fst.prodMk (D.letter.comp measurable_snd))).exp.ennreal_ofReal)
  change (∫⁻ x, F (past v a T i x,T^[i] x) ∂μ) ≤ _
  rw [fresh_tail D i hm]
  have hμ : MeasurePreserving T μ μ := ⟨D.shift,D.stationary⟩
  have hp := posterior_map (μ := μ) D.observable measurable_id D.letter
  refine lintegral_mono_ae ?_
  filter_upwards [(hμ.iterate i).quasiMeasurePreserving.ae
    (ae_of_ae_map D.observable.aemeasurable hp),state D i] with x hx hv
  let r := past v a T i x
  have h := hs r
  rw [show current D i r = v (T^[i] x) from hv] at h
  change posterior μ v a (v (T^[i] x)) = _ at hx
  rw [Kernel.map_apply _ D.letter] at hx
  have hk : Measurable (fun b ↦ mass (g (r,b))) :=
    (hg.comp (measurable_const.prodMk measurable_id)).exp.ennreal_ofReal
  rw [hx,lintegral_map hk D.letter] at h
  exact le_trans (lintegral_const_mul (μ := posterior μ v id (v (T^[i] x))) (H r)
    (hk.comp D.letter)).le (mul_le_of_le_one_right' h)

end Fair

section Ledger

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}

abbrev Scores (Y A : Type*) := ∀ n : ℕ, History Y A n × A → ℝ

def account (G : Scores Y A) (i : ℕ) : (m : ℕ) → History Y A (i+m) → ℝ
  | 0 => fun _ ↦ 0
  | m+1 => fun r ↦
    let t := shorten (Nat.le_succ (i+m)) r
    account G i m t + G (i+m) (t,r.2 (Fin.last (i+m)))

lemma account_m {G : Scores Y A} (hg : ∀ t, Measurable (G t)) (i m : ℕ) :
    Measurable (account G i m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hr := shorten_m (M := Y) (A := A) (Nat.le_succ (i+m))
    exact (ih.comp hr).add ((hg _).comp
      (hr.prodMk ((measurable_pi_apply (Fin.last (i+m))).comp measurable_snd)))

omit [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] in
theorem sampled (G : Scores Y A) (i m : ℕ) (x : Ω) :
    account G i m (past v a T (i+m) x) =
      ∑ j ∈ Finset.range m, G (i+j) (past v a T (i+j) x,a (T^[i+j] x)) := by
  induction m with
  | zero => simp [account]
  | succ m ih =>
    rw [Finset.sum_range_succ,← ih]
    rfl

omit [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A] in
lemma account_step (G : Scores Y A) (i m : ℕ) (x : Ω) :
    account G i (m+1) (past v a T (i+(m+1)) x) =
      account G i m (past v a T (i+m) x) +
        G (i+m) (past v a T (i+m) x,a (T^[i+m] x)) := rfl

end Ledger

section Credit

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}

theorem finance (D : Record μ v T a) {G : Scores Y A} (hG : ∀ j, Measurable (G j))
    (hg : ∀ j, Safe D j (G j)) {H : History Y A i → ℝ≥0∞} (hh : Measurable H) (m : ℕ) :
    (∫⁻ x, H (past v a T i x) * mass (account G i m (past v a T (i+m) x)) ∂μ) ≤
      ∫⁻ x, H (past v a T i x) ∂μ := by
  induction m with
  | zero => simp [account,mass]
  | succ m ih =>
    let w (h : History Y A (i+m)) := H (shorten (Nat.le_add_right i m) h) *
      mass (account G i m h)
    have hm : Measurable w := (hh.comp (shorten_m _)).mul
      (account_m hG i m).exp.ennreal_ofReal
    refine le_trans ?_ ih
    simp_rw [account_step,← mass_mul,← mul_assoc]
    exact pay D (hG (i+m)) (hg (i+m)) hm

variable {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    {Q : Ω → U} {G : U → Scores Y A}

def profit (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (a : Ω → A)
    (T : Ω → Ω) (Q : Ω → U) (i m : ℕ) (x : Ω) :=
  loss (belief μ v (tape T a) i x) Q x - loss (belief μ v (tape T a) (i+m) x) Q x

def score (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (Q : Ω → U)
    (G : U → Scores Y A) (i m : ℕ) (x : Ω) :=
  ∑ j ∈ Finset.range m, G (Q x) (i+j) (past v a T (i+j) x,a (T^[i+j] x))

theorem predict (D : Record μ v T a) (hq : Measurable Q)
    (hG : ∀ u j, Measurable (G u j)) (hg : ∀ u j, Safe D j (G u j)) (i m : ℕ) (t : ℝ) :
    μ {x | ¬ (score v a T Q G i m x - t ≤ profit μ v a T Q i m x)} ≤ mass (-t) := by
  let f := shorten (M := Y) (A := A) (Nat.le_add_right i m)
  have hpay (u : U) :=
    finance D (hG u) (hg u) (i := i)
      ((Readings.source μ (past v a T i)).measurable_coe (level hq u)) m
  have hh := trial μ (past_m D (i+m)) (show Measurable f from shorten_m _) hq
    (fun u ↦ account_m (hG u) i m) hpay t
  simp_rw [sampled] at hh
  exact hh

end Credit

end Forecasts
end
