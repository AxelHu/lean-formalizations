import ExteriorCosts
import GaugedCovers
import AveragedSeries

/-! ### GaugeIncrement -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

/-- Above a fixed threshold the wave divided by its argument decreases. -/
theorem wave_ratio {x y : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) (hy : x ≤ y) :
    x * wave y ≤ y * wave x := by
  have xp := (Real.exp_pos _).trans_le hx
  have yp := xp.trans_le hy
  have l := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at l
  have l1 := (Real.one_le_exp zero_le_one).trans l
  have lp := zero_lt_one.trans_le l1
  have ly := Real.log_le_log xp hy
  have eq {z : ℝ} (p : 1 ≤ Real.log z) (q : 0 < z) :
      loglog z = Real.log (Real.log z) := by
    have h := (Real.le_log_iff_exp_le q).mp (zero_le_one.trans p)
    rw [Real.exp_zero] at h
    rw [loglog,max_eq_right h,max_eq_right p]
  have big := Real.log_le_log (Real.exp_pos _) l
  rw [Real.log_exp] at big
  have aux {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
      u * (Real.log v - Real.log u) ≤ v - u := by
    rw [← Real.log_div hv.ne' hu.ne']
    have e := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv hu)) hu.le
    rw [mul_sub,mul_div_cancel₀ _ hu.ne',mul_one] at e
    exact e
  have h : x * loglog y ≤ y * loglog x := by
    rw [eq l1 xp,eq (l1.trans ly) yp]
    have j := aux lp (lp.trans_le ly)
    have k : Real.log (Real.log y) - Real.log (Real.log x) ≤
        Real.log y - Real.log x :=
      (le_mul_of_one_le_left (sub_nonneg.mpr (Real.log_le_log lp ly)) l1).trans j
    nlinarith only [mul_le_mul_of_nonneg_left k xp.le,aux xp yp,
      le_mul_of_one_le_right (sub_nonneg.mpr hy) big]
  apply le_of_sq_le_sq _ (mul_nonneg yp.le (wave_nonneg _))
  rw [mul_pow,mul_pow,wave_sq xp.le,wave_sq yp.le]
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg xp.le yp.le)]

theorem wave_increment {t : ℝ} (pt : 0 < t) :
    ∃ K ≥ 0, ∀ x ≥ 0, ∀ y ≥ 0, wave (x+y) ≤ wave x + t*y + K := by
  obtain ⟨M,m,upper⟩ := wave_slope (half_pos pt)
  let R := max (Real.exp (Real.exp 1)) (M/(t/2))
  have r : 0 < R := (Real.exp_pos _).trans_le (le_max_left _ _)
  refine ⟨t*R+M,by positivity,fun x px y py => ?_⟩
  rcases le_total x R with h|h
  · linarith [upper (x+y) (add_nonneg px py),wave_nonneg x,
      mul_le_mul_of_nonneg_left h pt.le,mul_nonneg pt.le py,mul_nonneg pt.le r.le]
  have hp := r.trans_le h
  have sm := (div_le_iff₀ (half_pos pt)).mp ((le_max_right _ _).trans h)
  have low : wave x ≤ t*x := by linarith [upper x px]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  apply le_of_mul_le_mul_left _ hp
  linarith [wave_ratio ((le_max_left _ _).trans h) (le_add_of_nonneg_right py),
    mul_le_mul_of_nonneg_left low py]

theorem wave_subscale {a x : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1) (px : 0 ≤ x) :
    wave (a*x) ≤ Real.sqrt a * wave x := by
  unfold wave
  rw [Real.sqrt_mul ha.1.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (loglog_mono (mul_le_of_le_one_left px ha.2)))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- Spending a loss exp(u ω) in the modulus of continuity. -/
theorem wave_spend {a d c u : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hd : 0 < d) (hc : 0 < c) (hu : 0 ≤ u) :
    ∃ K ≥ 0, ∀ L ≥ 0, ∀ x ≥ 0, ∀ y : ℝ, a*x - L - u*wave x ≤ y →
      -d*y + c*wave y ≤ -(a*d)*x + (d*u + c*Real.sqrt a)*wave x + d*L + K := by
  obtain ⟨M,pM,shift⟩ := wave_increment (div_pos hd hc)
  refine ⟨c*M,mul_nonneg hc.le pM,fun L pL x px y h => ?_⟩
  have b := mul_le_mul_of_nonneg_left (wave_subscale ha px) hc.le
  rcases le_total y (a*x) with q|q
  · linarith only [mul_le_mul_of_nonneg_left h hd.le,
      mul_le_mul_of_nonneg_left (wave_mono q) hc.le,b,mul_nonneg hc.le pM]
  have e := shift _ (mul_nonneg ha.1.le px) (y-a*x) (sub_nonneg.mpr q)
  rw [show a*x+(y-a*x) = y by ring] at e
  have r := mul_le_mul_of_nonneg_left e hc.le
  rw [mul_add,mul_add,← mul_assoc c (d/c),mul_div_cancel₀ _ hc.ne'] at r
  linarith only [r,b,mul_nonneg hd.le pL,
    mul_nonneg (mul_nonneg hd.le hu) (wave_nonneg x)]

end Passage
end FlagRecovery.Barrier
end

/-! ### GaugeSpending -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric Filter Topology
open scoped ENNReal NNReal

variable {a d c u : ℝ}

theorem gauge_zero (ha : 0 < a) (c : ℝ) : gauge a c 0 = 0 := by
  rw [gauge,ENNReal.zero_rpow_of_pos ha,zero_mul]

theorem gauge_finite (a c : ℝ) {x : ℝ≥0∞} (p : x ≠ 0) (h : x ≤ 1) :
    gauge a c x ≠ ∞ := by
  have e := (lt_of_le_of_lt h ENNReal.one_lt_top).ne
  have q := ENNReal.toReal_pos p e
  have l := gauge_real a c q
  rw [ENNReal.ofReal_toReal e] at l
  rw [l]
  exact ENNReal.ofReal_ne_top

theorem gauge_spend (ha : a ∈ Set.Ioc (0:ℝ) 1) (hd : 0 < d) (hc : 0 < c)
    (hu : 0 ≤ u) {L : ℝ} (hL : 0 ≤ L) :
    ∃ V : ℝ≥0∞, V ≠ 0 ∧ V ≠ ∞ ∧ ∀ x : ℝ≥0∞, x ≤ 1 → ∀ y : ℝ≥0∞,
      y ≤ ENNReal.ofReal (Real.exp L) * gauge a u x →
      gauge d c y ≤ V * gauge (a*d) (d*u+c*Real.sqrt a) x := by
  obtain ⟨K,_,pay⟩ := wave_spend ha hd hc hu
  refine ⟨ENNReal.ofReal (Real.exp (d*L+K)),
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne',ENNReal.ofReal_ne_top,fun x hx y h => ?_⟩
  by_cases z : y = 0
  · rw [z,gauge_zero hd]; exact bot_le
  have xn : x ≠ 0 := by
    rintro rfl
    rw [gauge_zero ha.1,mul_zero] at h
    exact z (nonpos_iff_eq_zero.mp h)
  have xt := (lt_of_le_of_lt hx ENNReal.one_lt_top).ne
  have yt := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (gauge_finite a u xn hx)) h
  have xp := ENNReal.toReal_pos xn xt
  have yp := ENNReal.toReal_pos z yt
  have x1 : x.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx
  generalize ex : x.toReal = X at xp x1
  generalize ey : y.toReal = Y at yp
  have sx : ENNReal.ofReal X = x := ex ▸ ENNReal.ofReal_toReal xt
  have sy : ENNReal.ofReal Y = y := ey ▸ ENNReal.ofReal_toReal yt
  rw [← sx,← sy,gauge_real a u xp,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    chargeAt,← Real.exp_add] at h
  rw [← sx,← sy,gauge_real _ _ xp,gauge_real _ _ yp,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,chargeAt,chargeAt,← Real.exp_add]
  have e := Real.log_le_log yp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h)
  rw [Real.log_exp] at e
  have m := pay L hL (-Real.log X) (neg_nonneg.mpr (Real.log_nonpos xp.le x1))
    (-Real.log Y) (by linarith)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

end Passage
end FlagRecovery.Barrier
end

/-! ### ModulusTransfer -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric Filter Topology
open scoped ENNReal NNReal

variable {a u : ℝ}

theorem modulus_mesh (ha : 0 < a) (hu : 0 ≤ u) (L : ℝ) {R : ℝ≥0∞} (pr : 0 < R) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≤ 1 ∧ ∀ z ≤ δ,
        ENNReal.ofReal (Real.exp L) * gauge a u z ≤ R := by
  have p : 0 < min R 1 := lt_min pr zero_lt_one
  have q : min R 1 ≠ ∞ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  have r := ENNReal.toReal_pos p.ne' q
  let H := Real.log (min R 1).toReal
  obtain ⟨M,m,small⟩ := wave_slope (show 0 < a/2/(u+1) by positivity)
  let T := max 0 ((L+(u+1)*M-H)/(a/2))
  refine ⟨ENNReal.ofReal (Real.exp (-T)),ENNReal.ofReal_pos.mpr (Real.exp_pos _),
    ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))),
    fun z h => ?_⟩
  by_cases nz : z = 0
  · rw [nz,gauge_zero ha,mul_zero]; exact bot_le
  have tz := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have zp := ENNReal.toReal_pos nz tz
  have b := Real.log_le_log zp (by
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h :
      z.toReal ≤ Real.exp (-T))
  rw [Real.log_exp] at b
  have t : 0 ≤ T := le_max_left _ _
  have e := mul_le_mul_of_nonneg_left (small (-Real.log z.toReal) (by linarith))
    (show 0 ≤ u+1 by positivity)
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ (by positivity : u+1 ≠ 0)] at e
  have g := (div_le_iff₀ (half_pos ha)).mp (show (L+(u+1)*M-H)/(a/2) ≤ T from le_max_right _ _)
  have w : L + (a*Real.log z.toReal + u*wave (-Real.log z.toReal)) ≤ H := by
    linarith only [wave_nonneg (-Real.log z.toReal),g,e,mul_le_mul_of_nonneg_left b ha.le]
  have l := gauge_real a u zp
  rw [ENNReal.ofReal_toReal tz] at l
  refine le_trans ?_ (min_le_left _ 1)
  rw [l,← ENNReal.ofReal_mul (Real.exp_pos _).le,chargeAt,← Real.exp_add]
  exact (ENNReal.ofReal_le_ofReal ((Real.le_log_iff_exp_le r).mp w)).trans_eq
    (ENNReal.ofReal_toReal q)

variable {E F : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F] {X : Set E}
    {d c : ℝ} {f : E → F}

/-- A modulus on a piece. It is enough to control covers of diameter ≤ 1. -/
def ModulusOn (a u : ℝ) (f : E → F) (X : Set E) :=
  ∃ L ≥ 0, ∀ T, ediam T ≤ 1 →
    ediam (f '' (T ∩ X)) ≤ ENNReal.ofReal (Real.exp L) * gauge a u (ediam T)

theorem ModulusOn.null (h : ModulusOn a u f X) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hu : 0 ≤ u) (hd : 0 < d) (hc : 0 < c)
    (null : Measure.mkMetric (gauge (a*d) (d*u+c*Real.sqrt a)) X = 0) :
    Measure.mkMetric (gauge d c) (f '' X) = 0 := by
  obtain ⟨L,pL,m⟩ := h
  obtain ⟨V,nV,tV,pay⟩ := gauge_spend ha hd hc hu pL
  refine le_antisymm (le_trans ?_ (show V*Measure.mkMetric
    (gauge (a*d) (d*u+c*Real.sqrt a)) X ≤ 0 by rw [null,mul_zero])) bot_le
  simp only [Measure.mkMetric_apply, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne nV tV,
    ← ENNReal.tsum_mul_left]
  refine iSup_le fun R => iSup_le fun hR => ?_
  obtain ⟨δ,pδ,dδ,hδ⟩ := modulus_mesh ha.1 hu L hR
  refine le_iSup₂_of_le δ pδ <| iInf₂_mono' fun T cover =>
    ⟨fun n => f '' (T n ∩ X),?_,iInf_mono' fun small =>
      ⟨fun n => (m (T n) ((small n).trans dδ)).trans (hδ _ (small n)),?_⟩⟩
  · grw [← Set.image_iUnion, ← Set.iUnion_inter, ← cover, Set.inter_self]
  refine ENNReal.tsum_le_tsum fun n => ?_
  simp only [iSup_le_iff,Set.image_nonempty]
  intro e
  have e' := Set.Nonempty.mono (Set.inter_subset_left (s := T n)) e
  exact (pay _ ((small n).trans dδ) _ (m (T n) ((small n).trans dδ))).trans
    (le_iSup_of_le e' le_rfl)

end Passage
end FlagRecovery.Barrier
end

/-! ### ModulusObservation -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric Filter Topology
open scoped ENNReal NNReal

variable {E F : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F] {X : Set E} {μ : Measure E}
    {a d c u : ℝ} {f : E → F}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
theorem ModulusOn.mono {U : Set E} (h : ModulusOn a u f U) (sub : X ⊆ U) :
    ModulusOn a u f X := by
  obtain ⟨L,pL,m⟩ := h
  exact ⟨L,pL,fun T t => (ediam_mono (Set.image_mono
    (Set.inter_subset_inter_right T sub))).trans (m T t)⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
theorem holder_modulus {C b : ℝ≥0} (h : HolderOnWith C b f X) :
    ModulusOn (b:ℝ) 0 f X := by
  have le : (1:ℝ) ≤ C+1 := le_add_of_nonneg_left C.coe_nonneg
  refine ⟨Real.log (C+1),Real.log_nonneg le,fun T _ => ?_⟩
  rw [Real.exp_log (zero_lt_one.trans_le le)]
  refine (h.ediam_image_inter_le _).trans (mul_le_mul' ?_ (gauge_lower _ le_rfl _))
  simpa using (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one :
    (C:ℝ) ≤ C+1))

omit [MetricSpace E] [BorelSpace E] [MetricSpace F] [BorelSpace F] in
theorem carried_singular {ν : Measure F} (hf : Measurable f)
    (full : μ Xᶜ = 0) (null : ν (f '' X) = 0) : μ.map f ⟂ₘ ν := by
  let U := toMeasurable ν (f '' X)
  have m : MeasurableSet U := measurableSet_toMeasurable _ _
  refine ⟨Uᶜ,m.compl,?_,?_⟩
  · rw [Measure.map_apply hf m.compl]
    exact measure_mono_null (Set.compl_subset_compl.mpr
      (fun x hx => subset_toMeasurable _ _ (Set.mem_image_of_mem f hx))) full
  rw [compl_compl]
  exact (measure_toMeasurable _).trans null

theorem modulus_parts (ha : a ∈ Set.Ioc (0:ℝ) 1) (hu : 0 ≤ u) (hd : 0 < d)
    (hc : 0 < c) (full : μ Xᶜ = 0)
    (null : Measure.mkMetric (gauge (a*d) (d*u+c*Real.sqrt a)) X = 0)
    (hf : Measurable f) {U : ℕ → Set E} (parts : μ (⋃ n, U n)ᶜ = 0)
    (m : ∀ n, ModulusOn a u f (U n)) :
    μ.map f ⟂ₘ Measure.mkMetric (gauge d c) := by
  apply carried_singular (X := X ∩ (⋃ n, U n)) hf
  · rw [Set.compl_inter]; exact measure_union_null full parts
  rw [Set.inter_iUnion,Set.image_iUnion]
  apply measure_iUnion_null
  exact fun n => ((m n).mono Set.inter_subset_right).null ha hu hd hc
    (measure_mono_null Set.inter_subset_left null)

/-- No loss in the boundary coefficient when 0 < b ≤ 1. -/
theorem holder_gauge {b : ℝ≥0} (hb : (b:ℝ) ∈ Set.Ioc (0:ℝ) 1) (hd : 0 < d)
    (hc : 0 < c) (full : μ Xᶜ = 0)
    (null : Measure.mkMetric (gauge ((b:ℝ)*d) c) X = 0)
    (hf : Measurable f) {U : ℕ → Set E} (parts : μ (⋃ n, U n)ᶜ = 0)
    (m : ∀ n, ∃ C, HolderOnWith C b f (U n)) :
    μ.map f ⟂ₘ Measure.mkMetric (gauge d (c/Real.sqrt b)) := by
  have p := Real.sqrt_pos.mpr hb.1
  refine modulus_parts hb (u := 0) le_rfl hd (div_pos hc p) full ?_ hf parts ?_
  · rw [mul_zero,zero_add,div_mul_cancel₀ _ p.ne']
    exact null
  intro n
  obtain ⟨_,h⟩ := m n
  exact holder_modulus h

end Passage
end FlagRecovery.Barrier
end

/-! ### SeriesObservations -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Address
open scoped ENNReal

variable {I J E : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (p : Measure I) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})
    (v : I → J) (A : I → E →L[ℝ] E) (b : I → E)

variable {t : ℝ} {r : ℕ}

variable {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F]

/-- For each output dimension d and exponent a with ad = r+t,
    the same positive gauge gain works for every translation
    and countably piecewise Hölder reading. -/
theorem average_observation (hr : r+1 ≤ Module.finrank ℝ E)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (onto : ∀ i, Function.Surjective (A i))
    (neg : exponent (law p hp) A < 0)
    (test : FractionalSavings (law p hp) A r t) :
    ∃ c > 0, ∀ b,
      let μ := (iid p).map (coded (affine (fun i => (A i).toLinearMap) b))
      ∀ (a : NNReal) (d : ℝ), (a:ℝ) ∈ Set.Ioc (0:ℝ) 1 → 0 < d → (a:ℝ)*d = r+t →
      ∀ f : E → F, Measurable f → ∀ U : ℕ → Set E, μ (⋃ n, U n)ᶜ = 0 →
      (∀ n, ∃ C, HolderOnWith C a f (U n)) →
        μ.map f ⟂ₘ Measure.mkMetric (gauge d (c/Real.sqrt a)) := by
  obtain ⟨c,pc,h⟩ := average_gauge p hp A hr ht onto neg test
  refine ⟨c,pc,fun b a d ha hd eq f hf U full m => ?_⟩
  obtain ⟨X,_,all,null⟩ := h b
  exact holder_gauge ha hd pc all (by rw [eq]; exact null) hf full m

variable [MeasurableSingletonClass J] [StandardBorelSpace E]

attribute [local instance] jointSeries_finite

/-- For almost all mark sequences the exceptional set is fixed
    before any measurable observation is selected. -/
theorem conditional_observation (hr : r+1 ≤ Module.finrank ℝ E)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (onto : ∀ i, Function.Surjective (A i))
    (neg : exponent (law p hp) A < 0)
    (test : ObservedSavings (law p hp) v A r t) :
    ∃ c > 0, ∀ b, ∀ᵐ ω ∂(jointSeries p v A b).fst,
      let μ := (jointSeries p v A b).condKernel ω
      ∀ (a : NNReal) (d : ℝ), (a:ℝ) ∈ Set.Ioc (0:ℝ) 1 → 0 < d → (a:ℝ)*d = r+t →
      ∀ f : E → F, Measurable f → ∀ U : ℕ → Set E, μ (⋃ n, U n)ᶜ = 0 →
      (∀ n, ∃ C, HolderOnWith C a f (U n)) →
        μ.map f ⟂ₘ Measure.mkMetric (gauge d (c/Real.sqrt a)) := by
  obtain ⟨c,pc,h⟩ := average_conditional p hp v A hr ht onto neg test
  refine ⟨c,pc,fun b => ?_⟩
  filter_upwards [h b] with ω X
  obtain ⟨S,_,all,null⟩ := X
  intro μ a d ha hd eq f hf U full m
  exact holder_gauge ha hd pc all (by rw [eq]; exact null) hf full m

end Passage
end FlagRecovery.Barrier
end
