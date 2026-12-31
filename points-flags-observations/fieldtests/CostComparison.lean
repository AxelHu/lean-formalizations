import ReadingLimits
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.CompProdEqIff

/-! ### PairScalar -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

private def gap (x : ℝ) := 2 * klFun x - 3 * (x - 4 + 9 / (x + 2))
private def slope (x : ℝ) := 2 * Real.log x - 3 + 27 / (x + 2)^2

private lemma gap_d {x : ℝ} (hx : 0 < x) : HasDerivAt gap (slope x) x := by
  have hp : x + 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_klFun hx.ne').const_mul 2).sub
    ((((hasDerivAt_id' x).sub_const 4).add
      ((hasDerivAt_const x (9 : ℝ)).div ((hasDerivAt_id' x).add_const 2) hp)).const_mul 3)
  convert h using 1
  unfold slope
  ring

private lemma slope_d {x : ℝ} (hx : 0 < x) :
    HasDerivAt slope ((x-1)^2 * (x+8) * 2 / (x * (x+2)^3)) x := by
  have hp : (x + 2)^2 ≠ 0 := by positivity
  have h := (((Real.hasDerivAt_log hx.ne').const_mul 2).sub_const 3).add
    ((hasDerivAt_const x (27 : ℝ)).div (((hasDerivAt_id' x).add_const 2).pow 2) hp)
  convert h using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private lemma monotone_slope : MonotoneOn slope (Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun x hx ↦ (slope_d hx).continuousAt.continuousWithinAt)
    (f' := fun x ↦ (x-1)^2 * (x+8) * 2 / (x * (x+2)^3))
  · exact fun x hx ↦ (slope_d (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have h : 0 < x := interior_subset hx
    positivity

/-- A scalar lower bound with the sharp second-order term at density one. -/
theorem rational_kl {x : ℝ} (hx : 0 ≤ x) : 3 * (x-1)^2 ≤ 2 * (x+2) * klFun x := by
  rcases hx.eq_or_lt with h | hp
  · subst x
    norm_num [klFun]
  have h1 : slope 1 = 0 := by norm_num [slope]
  have h2 : gap 1 = 0 := by norm_num [gap, klFun]
  have h3 : 0 ≤ gap x := by
    rcases le_total 1 x with h | h
    · have hs : ∀ y ∈ Ici (1 : ℝ), 0 < y := fun _ hy ↦ lt_of_lt_of_le zero_lt_one hy
      have hmono : MonotoneOn gap (Ici 1) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
          (fun y hy ↦ (gap_d (hs y hy)).continuousAt.continuousWithinAt)
          (f' := slope) (fun y hy ↦ (gap_d (hs y (interior_subset hy))).hasDerivWithinAt) ?_
        intro y hy
        rw [← h1]
        exact monotone_slope (mem_Ioi.mpr zero_lt_one) (hs y (interior_subset hy)) (interior_subset hy)
      rw [← h2]
      exact hmono (mem_Ici.mpr le_rfl) h h
    · have hs : ∀ y ∈ Ioc (0 : ℝ) 1, 0 < y := fun _ hy ↦ hy.1
      have hm : AntitoneOn gap (Ioc 0 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
          (fun y hy ↦ (gap_d (hs y hy)).continuousAt.continuousWithinAt)
          (f' := slope) (fun y hy ↦ (gap_d (hs y (interior_subset hy))).hasDerivWithinAt) ?_
        intro y hy
        rw [← h1]
        exact monotone_slope (hs y (interior_subset hy)) (mem_Ioi.mpr zero_lt_one) (interior_subset hy).2
      rw [← h2]
      exact hm ⟨hp,h⟩ ⟨by norm_num,by norm_num⟩ h
  have hm := mul_nonneg (show 0 ≤ x + 2 by positivity) h3
  unfold gap at hm
  field_simp at hm
  linarith

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairDisintegration -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountableOrCountablyGenerated Y Z]
    {μ : Measure Y} [IsFiniteMeasure μ] {P Q : Kernel Y Z} [IsMarkovKernel P] [IsMarkovKernel Q]

/-- Identify the joint density with the measurable version of the conditional
density. There is no requirement on kernels at exceptional parameters. -/
theorem joint_density (h : μ ⊗ₘ P ≪ μ ⊗ₘ Q) :
    (μ ⊗ₘ P).rnDeriv (μ ⊗ₘ Q) =ᵐ[μ ⊗ₘ Q] (fun p ↦ P.rnDeriv Q p.1 p.2) := by
  have hd : (μ ⊗ₘ Q).withDensity (fun p ↦ P.rnDeriv Q p.1 p.2) = μ ⊗ₘ P := by
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs,
      Measure.lintegral_compProd ((Kernel.measurable_rnDeriv P Q).indicator hs),
      Measure.compProd_apply hs]
    apply lintegral_congr_ae
    filter_upwards [h.kernel_of_compProd] with y hy
    have hm : MeasurableSet (Prod.mk y ⁻¹' s) := measurable_prodMk_left hs
    have h' := Kernel.setLIntegral_rnDeriv hy hm
    rw [← h', ← lintegral_indicator hm]
    refine lintegral_congr fun z ↦ ?_
    by_cases hmem : (y,z) ∈ s
    · rw [indicator_of_mem hmem, indicator_of_mem (show z ∈ Prod.mk y ⁻¹' s from hmem)]
    · rw [indicator_of_notMem hmem, indicator_of_notMem (show z ∉ Prod.mk y ⁻¹' s from hmem)]
  have he := Measure.rnDeriv_withDensity (μ ⊗ₘ Q) (Kernel.measurable_rnDeriv P Q)
  rw [hd] at he
  exact he

theorem conditional_kl (h : μ ⊗ₘ P ≪ μ ⊗ₘ Q) :
    klDiv (μ ⊗ₘ P) (μ ⊗ₘ Q) = ∫⁻ y, klDiv (P y) (Q y) ∂μ := by
  let F := fun p : Y × Z ↦ ENNReal.ofReal (klFun (P.rnDeriv Q p.1 p.2).toReal)
  have hF : Measurable F :=
    (measurable_klFun.comp (Kernel.measurable_rnDeriv P Q).ennreal_toReal).ennreal_ofReal
  rw [klDiv_eq_lintegral_klFun_of_ac h]
  trans ∫⁻ p, F p ∂μ ⊗ₘ Q
  · apply lintegral_congr_ae
    filter_upwards [joint_density h] with p hp
    simp only [F, hp]
  rw [Measure.lintegral_compProd hF]
  apply lintegral_congr_ae
  filter_upwards [h.kernel_of_compProd] with y hy
  rw [klDiv_eq_lintegral_klFun_of_ac hy]
  apply lintegral_congr_ae
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := P) (η := Q) (a := y)] with z hz
  simp only [F, hz]

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairVariation -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

lemma two_densities {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3 * |(x-1)*(y-1)| ≤ (x+2) * klFun y + (y+2) * klFun x := by
  have hk := klFun_nonneg hx
  have hl := klFun_nonneg hy
  have h : (3 * |(x-1)*(y-1)|)^2 ≤ ((x+2) * klFun y + (y+2) * klFun x)^2 := by
    calc
      _ = 3 * (x-1)^2 * (3 * (y-1)^2) := by rw [mul_pow, sq_abs]; ring
      _ ≤ 2 * (x+2) * klFun x * (2 * (y+2) * klFun y) :=
        mul_le_mul (rational_kl hx) (rational_kl hy) (by positivity) (by positivity)
      _ ≤ _ := by
        linarith only [sq_nonneg ((x+2) * klFun y - (y+2) * klFun x)]
  exact le_of_sq_le_sq h (by positivity)

/-- The four costs have signs ++-- before centring. The constant terms are
what preserve the factor one instead of two in the integrated estimate. -/
lemma centred {x y c M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hM : c ≤ M) :
    6 * (x * c + y * c) + 3 * M * (1 + x * y) ≤
    6 * (c + (x * y) * c) + 3 * M * (x + y) +
      M * ((x+2) * klFun y + (y+2) * klFun x) := by
  have hm : |M - 2 * c| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := mul_le_mul hm (two_densities hx hy) (by positivity) (hc.trans hM)
  have h' : 3 * ((M - 2 * c) * ((x-1)*(y-1))) ≤
      M * ((x+2) * klFun y + (y+2) * klFun x) := by
    apply le_trans _ h
    rw [mul_left_comm |M - 2 * c|, ← abs_mul]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
  linarith only [h']

def loss (t : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (klFun t.toReal)

@[fun_prop] lemma measurable_loss : Measurable loss :=
  (measurable_klFun.comp ENNReal.measurable_toReal).ennreal_ofReal

theorem variation {x y c M : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) (hc : c ≤ M) (hM : M ≠ ∞) :
    6 * (x * c + y * c) + 3 * M * (1 + x * y) ≤
    6 * (c + (x * y) * c) + 3 * M * (x + y) +
      M * ((x+2) * loss y + (y+2) * loss x) := by
  have hct : c ≠ ∞ := ne_top_of_le_ne_top hM hc
  have h := ENNReal.ofReal_le_ofReal
    (centred (x := x.toReal) (y := y.toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg (ENNReal.toReal_mono hM hc))
  have hx' := klFun_nonneg (ENNReal.toReal_nonneg (a := x))
  have hy' := klFun_nonneg (ENNReal.toReal_nonneg (a := y))
  unfold loss
  simp (disch := positivity) only [ENNReal.ofReal_add,
    ENNReal.ofReal_mul, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_toReal hx, ENNReal.ofReal_toReal hy, ENNReal.ofReal_toReal hct,
    ENNReal.ofReal_toReal hM] at h
  exact h

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairCross -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Z : Type*} [MeasurableSpace Z] {P Q : Measure Z}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {c : Z × Z → ℝ≥0∞} {M : ℝ≥0∞}

def cross (P Q : Measure Z) (c : Z × Z → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ z, c z ∂P.prod Q

lemma cross_le (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hc : ∀ z, c z ≤ M) : cross P Q c ≤ M := by
  exact (lintegral_mono hc).trans (by simp)

lemma tilted (h : P ≪ Q) {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, P.rnDeriv Q z * f z ∂Q = ∫⁻ z, f z ∂P := by
  have he := lintegral_withDensity_eq_lintegral_mul Q (P.measurable_rnDeriv Q) hf
  rw [Measure.withDensity_rnDeriv_eq P Q h] at he
  exact he.symm

lemma tilt_left (h : P ≪ Q) (hc : Measurable c) (U : Measure Z) [IsProbabilityMeasure U] :
    ∫⁻ z, P.rnDeriv Q z.1 * c z ∂Q.prod U = cross P U c := by
  have hm : Measurable (fun z : Z × Z ↦ P.rnDeriv Q z.1 * c z) :=
    ((P.measurable_rnDeriv Q).comp measurable_fst).mul hc
  rw [cross, lintegral_prod_symm _ hm.aemeasurable, lintegral_prod_symm _ hc.aemeasurable]
  exact lintegral_congr fun _ ↦ tilted h (hc.comp measurable_prodMk_right)

lemma tilt_right (h : P ≪ Q) (hc : Measurable c) (U : Measure Z) [IsProbabilityMeasure U] :
    ∫⁻ z, P.rnDeriv Q z.2 * c z ∂U.prod Q = cross U P c := by
  have hm : Measurable (fun z : Z × Z ↦ P.rnDeriv Q z.2 * c z) :=
    ((P.measurable_rnDeriv Q).comp measurable_snd).mul hc
  rw [cross, lintegral_prod _ hm.aemeasurable, lintegral_prod _ hc.aemeasurable]
  exact lintegral_congr fun _ ↦ tilted h (hc.comp measurable_prodMk_left)

lemma tilt_both (h : P ≪ Q) (hc : Measurable c) :
    ∫⁻ z, P.rnDeriv Q z.1 * P.rnDeriv Q z.2 * c z ∂Q.prod Q = cross P P c := by
  have hm := ((P.measurable_rnDeriv Q).comp measurable_snd).mul hc
  simp_rw [mul_assoc]
  exact (tilt_left h hm Q).trans (tilt_right h hc P)

lemma avg_loss (h : P ≪ Q) :
    (∫⁻ z, (P.rnDeriv Q z.1 + 2) * loss (P.rnDeriv Q z.2) ∂Q.prod Q) =
    3 * klDiv P Q := by
  have hr := P.measurable_rnDeriv Q
  rw [lintegral_prod_mul (hr.add_const 2).aemeasurable (show Measurable (fun z ↦ loss (P.rnDeriv Q z)) from
      measurable_loss.comp hr).aemeasurable,
    lintegral_add_left hr, Measure.lintegral_rnDeriv h, klDiv_eq_lintegral_klFun_of_ac h]
  norm_num [loss]

lemma avg_loss_rev (h : P ≪ Q) :
    (∫⁻ z, (P.rnDeriv Q z.2 + 2) * loss (P.rnDeriv Q z.1) ∂Q.prod Q) =
    3 * klDiv P Q := by
  have hr := P.measurable_rnDeriv Q
  simp_rw [mul_comm (_ + 2) (loss _)]
  rw [lintegral_prod_mul (show Measurable (fun z ↦ loss (P.rnDeriv Q z)) from
      measurable_loss.comp hr).aemeasurable (hr.add_const 2).aemeasurable,
    lintegral_add_left hr, Measure.lintegral_rnDeriv h, klDiv_eq_lintegral_klFun_of_ac h]
  norm_num [loss, mul_comm]

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairBound -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Z : Type*} [MeasurableSpace Z] {P Q : Measure Z}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {c : Z × Z → ℝ≥0∞} {M : ℝ≥0∞}

lemma avg_first (h : P ≪ Q) :
    ∫⁻ z, P.rnDeriv Q z.1 ∂Q.prod Q = 1 := by
  simpa [cross] using tilt_left h (measurable_const (a := (1 : ℝ≥0∞))) Q

lemma avg_second (h : P ≪ Q) :
    ∫⁻ z, P.rnDeriv Q z.2 ∂Q.prod Q = 1 := by
  simpa [cross] using tilt_right h (measurable_const (a := (1 : ℝ≥0∞))) Q

lemma avg_both (h : P ≪ Q) :
    ∫⁻ z, P.rnDeriv Q z.1 * P.rnDeriv Q z.2 ∂Q.prod Q = 1 := by
  simpa [cross] using tilt_both h (measurable_const (a := (1 : ℝ≥0∞)))

lemma cross_bound (h : P ≪ Q) (hc : Measurable c) (hl : ∀ z, c z ≤ M) (hM : M ≠ ∞) :
    cross P Q c + cross Q P c ≤ cross Q Q c + cross P P c + M * klDiv P Q := by
  let r := P.rnDeriv Q
  have hr : Measurable r := P.measurable_rnDeriv Q
  have he : (∫⁻ z, 6 * (r z.1 * c z + r z.2 * c z) +
      3 * M * (1 + r z.1 * r z.2) ∂Q.prod Q) ≤
      ∫⁻ z, 6 * (c z + (r z.1 * r z.2) * c z) + 3 * M * (r z.1 + r z.2) +
      M * ((r z.1 + 2) * loss (r z.2) + (r z.2 + 2) * loss (r z.1)) ∂Q.prod Q := by
    apply lintegral_mono_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (P.rnDeriv_ne_top Q),
      Measure.quasiMeasurePreserving_snd.ae (P.rnDeriv_ne_top Q)] with z hx hy
    exact variation hx hy (hl z) hM
  simp (disch := fun_prop) only [lintegral_add_left, lintegral_const_mul] at he
  unfold r at he
  rw [tilt_left h hc Q, tilt_right h hc Q, tilt_both h hc, avg_both h, avg_first h,
    avg_second h, avg_loss h, avg_loss_rev h, lintegral_const, measure_univ, mul_one] at he
  apply (ENNReal.mul_le_mul_iff_right (a := 6) (by norm_num) (by finiteness)).mp
  apply ENNReal.le_of_add_le_add_right (a := 3 * M * (1 + 1)) (by finiteness)
  refine he.trans_eq ?_
  unfold cross
  ring

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairKernel -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {P Q : Kernel Y Z} [IsMarkovKernel P] [IsMarkovKernel Q]
    {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

def atCost (P Q : Kernel Y Z) (c : Y × (Z × Z) → ℝ≥0∞) (y : Y) :=
  cross (P y) (Q y) (fun z ↦ c (y,z))

@[fun_prop] theorem measurable_atCost (hc : Measurable c) :
    Measurable (atCost P Q c) := by
  have he := hc.lintegral_kernel_prod_right' (κ := P ×ₖ Q)
  simp_rw [Kernel.prod_apply] at he
  exact he

def compare (μ : Measure Y) (P Q : Kernel Y Z) (c : Y × (Z × Z) → ℝ≥0∞) :=
  ∫⁻ y, atCost P Q c y ∂μ

lemma compare_le (μ : Measure Y) [IsProbabilityMeasure μ] (P Q : Kernel Y Z)
    [IsMarkovKernel P] [IsMarkovKernel Q] (hc : ∀ z, c z ≤ M) :
    compare μ P Q c ≤ M := by
  have h : ∀ y, atCost P Q c y ≤ M := fun y ↦
    cross_le (c := fun z ↦ c (y,z)) (P y) (Q y) (fun z ↦ hc (y,z))
  exact (lintegral_mono h).trans (by simp)

variable [MeasurableSpace.CountableOrCountablyGenerated Y Z]
  (μ : Measure Y) [IsProbabilityMeasure μ]

theorem conditional_bound (P Q : Kernel Y Z) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hc : Measurable c) (hl : ∀ z, c z ≤ M) (hM : M ≠ ∞) :
    compare μ P Q c + compare μ Q P c ≤ compare μ Q Q c + compare μ P P c +
      M * klDiv (μ ⊗ₘ P) (μ ⊗ₘ Q) := by
  by_cases h : μ ⊗ₘ P ≪ μ ⊗ₘ Q
  · have h1 := measurable_atCost (P := P) (Q := Q) hc
    have h2 := measurable_atCost (P := Q) (Q := Q) hc
    have h3 := measurable_atCost (P := P) (Q := P) hc
    unfold compare
    rw [conditional_kl h, ← lintegral_const_mul' M _ hM,
      ← lintegral_add_left h1, ← lintegral_add_left h2, ← lintegral_add_left (h2.add h3)]
    apply lintegral_mono_ae
    filter_upwards [h.kernel_of_compProd] with y hy
    exact cross_bound hy (hc.comp measurable_prodMk_left) (fun z ↦ hl (y,z)) hM
  by_cases h0 : M = 0
  · have hp := compare_le μ P Q hl
    have hq := compare_le μ Q P hl
    rw [h0, nonpos_iff_eq_zero] at hp hq
    simp [hp, hq]
  simp [klDiv_of_not_ac h, ENNReal.mul_top h0]

end PairCost

end FlagRecovery.Decoder
end
