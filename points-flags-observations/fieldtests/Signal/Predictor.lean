import Fibres.Reference

/-! # Iterating a fair test at each proposed centre -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Signal
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions

section Capital

variable {Ω Y A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace A] [Nonempty A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}

/-- A one-step test of a proposed value, followed by a new proposal. -/
structure Bet (Y A : Type*) [MeasurableSpace Y] [MeasurableSpace A] where
  gain : (Y × A) × ℝ → ℝ≥0∞
  move : (Y × A) × ℝ → ℝ
  hgain : Measurable gain
  hmove : Measurable move

def capital (B : Bet Y A) (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) : ℕ → Ω → ℝ → ℝ≥0∞
  | 0, _, _ => 1
  | n+1, x, r =>
    B.gain ((v x, a x),r) * capital B v a T n (T x) (B.move ((v x, a x),r))

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y] [Nonempty Y]
  [StandardBorelSpace A] [Nonempty A] [IsProbabilityMeasure μ] in
lemma capital_pair_m (B : Bet Y A) (D : Record μ v T a) (n : ℕ) :
    Measurable (fun z : Ω × ℝ ↦ capital B v a T n z.1 z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ j ih =>
    have h : Measurable (fun z : Ω × ℝ ↦ ((v z.1, a z.1), z.2)) :=
      ((D.observable.prodMk D.letter).comp measurable_fst).prodMk measurable_snd
    exact (B.hgain.comp h).mul (ih.comp ((D.shift.comp measurable_fst).prodMk
      (B.hmove.comp h)))

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y] [Nonempty Y] in
lemma recenter (D : Record μ v T a) {P : Y → Prop} (h : ∀ᵐ y ∂μ.map v, P y) :
    ∀ᵐ y ∂μ.map v, ∀ᵐ b ∂posterior μ v a y, P (D.pull (y,b)) := by
  have hy : ∀ᵐ y ∂(μ.map fun x ↦ (v x, a x)).map D.pull, P y := by
    rw [D.reset]
    exact h
  have hp := ae_of_ae_map D.map_pull.aemeasurable hy
  rw [joint_posterior D.letter] at hp
  exact Measure.ae_ae_of_ae_compProd hp

omit [Nonempty Y] in
/-- The null set in the base is independent of the proposed value. -/
theorem budget (D : Record μ v T a) (B : Bet Y A)
    (hb : ∀ᵐ y ∂μ.map v, ∀ r, (∫⁻ b, B.gain ((y,b),r) ∂posterior μ v a y) ≤ 1) (n : ℕ) :
    ∀ᵐ y ∂μ.map v, ∀ r, (∫⁻ x, capital B v a T n x r ∂posterior μ v id y) ≤ 1 := by
  induction n with
  | zero => simp [capital]
  | succ n ih =>
    have hp := D.pair_posterior measurable_id
    have hq := posterior_map (μ := μ) D.observable measurable_id (D.letter.prodMk D.shift)
    filter_upwards [recenter D ih, hp, hq, posterior_fibre μ D.observable, hb]
      with y hy hp hq hf hb
    intro r
    let F := fun z : A × Ω ↦
      B.gain ((y,z.1),r) * capital B v a T n z.2 (B.move ((y,z.1),r))
    have hF : Measurable F := by
      have H := capital_pair_m B D n
      have h : Measurable (fun z : A × Ω ↦ ((y,z.1),r)) := by fun_prop
      exact (B.hgain.comp h).mul (H.comp (measurable_snd.prodMk (B.hmove.comp h)))
    change _ = ((posterior μ v id).map (fun x ↦ (a x,T x))) y at hq
    rw [Kernel.map_apply _ (D.letter.prodMk D.shift)] at hq
    calc
      _ = ∫⁻ x, F (a x,T x) ∂posterior μ v id y := by
        apply lintegral_congr_ae
        filter_upwards [hf] with x hx
        simp only [capital, hx, F]
      _ = ∫⁻ z, F z ∂(posterior μ v id y).map (fun x ↦ (a x,T x)) :=
        (lintegral_map hF (D.letter.prodMk D.shift)).symm
      _ ≤ 1 := by
        rw [← hq]
        change (∫⁻ z, F z ∂posterior μ v (fun x ↦ (a x, id (T x))) y) ≤ 1
        rw [hp, Kernel.lintegral_compProd _ _ _ hF]
        refine le_trans (lintegral_mono_ae ?_) (hb r)
        filter_upwards [hy] with b h
        rw [Kernel.comap_apply]
        dsimp only [F]
        rw [lintegral_const_mul _ (show Measurable (fun x ↦ capital B v a T n x
          (B.move ((y,b),r))) from (capital_pair_m B D n).comp
            (measurable_id.prodMk measurable_const))]
        exact mul_le_of_le_one_right' (h _)

end Capital

section Witness

variable {Y A : Type*} [MeasurableSpace Y] [MeasurableSpace A]

/-- A test of the proposed coordinate and a centred test of the letter. -/
structure Witness (κ : Kernel Y A) where
  d : Y × A → ℝ
  test : ℝ → ℝ
  L : ℝ
  L₀ : 0 ≤ L
  hd : Measurable d
  ht : Measurable test
  bd : ∀ z, |d z| ≤ 1
  bt : ∀ x, |test x| ≤ 1
  lip : ∀ r s, |test r - test s| ≤ L * |r - s|
  mean : ∀ y, (∫ b, d (y,b) ∂κ y) = 0

namespace Witness

variable {κ : Kernel Y A} (W : Witness κ)

def value (z : (Y × A) × ℝ) := W.d z.1 * W.test z.2

lemma measurable : Measurable W.value :=
  (W.hd.comp measurable_fst).mul (W.ht.comp measurable_snd)

lemma bound (z : (Y × A) × ℝ) : |W.value z| ≤ 1 := by
  rw [value, abs_mul]
  exact mul_le_one₀ (W.bd _) (abs_nonneg _) (W.bt _)

lemma vary (y : Y × A) (r s : ℝ) :
    |W.value (y,r) - W.value (y,s)| ≤ W.L * |r-s| := by
  simp only [value, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (W.bd y)).trans (W.lip r s)

lemma mean_zero (y : Y) (r : ℝ) : (∫ b, W.value ((y,b),r) ∂κ y) = 0 := by
  simp only [value, integral_mul_const, W.mean, zero_mul]

def bet (ε : ℝ) {m : (Y × A) × ℝ → ℝ} (hm : Measurable m) : Bet Y A where
  gain z := ENNReal.ofReal (1 + ε * W.value z)
  move := m
  hgain := (measurable_const.add (measurable_const.mul W.measurable)).ennreal_ofReal
  hmove := hm

lemma fair [IsMarkovKernel κ] {ε : ℝ} (h : |ε| ≤ 1)
    {m : (Y × A) × ℝ → ℝ} (hm : Measurable m) (y : Y) (r : ℝ) :
    (∫⁻ b, (W.bet ε hm).gain ((y,b),r) ∂κ y) ≤ 1 := by
  let f := fun b ↦ W.value ((y,b),r)
  have hf : Measurable f := W.measurable.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hi : Integrable f (κ y) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ (fun b ↦ by
      rw [Real.norm_eq_abs]; exact W.bound _))
  have hn : 0 ≤ᵐ[κ y] fun b ↦ 1 + ε * f b := by
    filter_upwards with b
    have h' : |ε * f b| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ h (abs_nonneg _) (W.bound _)
    change (0:ℝ) ≤ _
    linarith [(abs_le.mp h').1]
  change (∫⁻ b, ENNReal.ofReal (1 + ε * f b) ∂κ y) ≤ 1
  have hh' : Integrable (fun b ↦ 1 + ε * f b) (κ y) :=
    (integrable_const _).add (hi.const_mul ε)
  rw [← ofReal_integral_eq_lintegral_ofReal hh' hn,
    integral_add (integrable_const _) (hi.const_mul ε), integral_const_mul]
  have hh : (∫ b, f b ∂κ y) = 0 := W.mean_zero _ _
  simp [hh]

end Witness

end Witness

end Signal
end
