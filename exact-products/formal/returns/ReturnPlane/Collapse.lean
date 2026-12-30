import ReturnPlane.Names
import ReturnPlane.Waiting
import CountableLine.FiniteWords
import ReturnPlane.Clock

/-! # Zero dimension at infinite mean loss -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open Drift

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {T : Ω → Ω}

/-- Positive costs with infinite mean exceed any linear budget
eventually on almost every ergodic path. -/
theorem escape (erg : Ergodic T μ) (m : Measurable f) (nn : ∀ x, 0 ≤ f x)
    (inf : ¬ Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => total T f n x / n) atTop atTop := by
  let g := fun (k : ℕ) x => min (f x) (k:ℝ)
  have mg (k) : Measurable (g k) := m.min measurable_const
  have gn (k x) : 0 ≤ g k x := le_min (nn x) (Nat.cast_nonneg k)
  have ig (k) : Integrable (g k) μ :=
    (integrable_const (k:ℝ)).mono_nonneg (mg k).aestronglyMeasurable
      (ae_of_all _ (gn k)) (ae_of_all _ fun x => min_le_right _ _)
  have huge : ∀ a : ℝ, ∃ k, a < ∫ x, g k x ∂μ := by
    intro a
    by_contra! cap
    apply inf
    refine ⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all μ nn)).mpr ?_⟩
    have eq : (fun x => ENNReal.ofReal (f x)) =
        (fun x => ⨆ k, ENNReal.ofReal (g k x)) := by
      funext x
      apply le_antisymm
      · apply le_iSup_of_le ⌈f x⌉₊
        dsimp only [g]
        rw [min_eq_left (Nat.le_ceil _)]
      exact iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    rw [eq,lintegral_iSup (fun k => (mg k).ennreal_ofReal) (fun i j h x =>
      ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h)))]
    refine lt_of_le_of_lt ?_ (show ENNReal.ofReal a < ∞ from ENNReal.ofReal_lt_top)
    apply iSup_le
    intro k
    have z := (hasFiniteIntegral_iff_ofReal (ae_of_all μ (gn k))).mp (ig k).2
    have e := ENNReal.ofReal_le_ofReal (cap k)
    rwa [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ (gn k)) (ig k).1,
      ENNReal.ofReal_toReal z.ne] at e
  have enough (k : ℕ) : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, (k:ℝ) ≤ total T f n x / n := by
    obtain ⟨l,hl⟩ := huge k
    filter_upwards [point_lower erg (mg l) (ig l) (fun _ => min_le_right _ _) hl] with x hx
    filter_upwards [hx,eventually_gt_atTop 0] with n hn pos
    rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm]
    exact hn.trans (Finset.sum_le_sum fun _ _ => min_le_left _ _)
  filter_upwards [ae_all_iff.mpr enough] with x hx
  refine tendsto_atTop.2 fun a => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt a
  exact (hx k).mono fun _ hn => hk.le.trans hn

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Report

section
variable {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A prefix can be charged at reference probabilities, even when
the true law is singular relative to the infinite product reference. -/
theorem reference (X : ℕ → Report Ω I) (q : ℕ → I → ℝ)
    (nonneg : ∀ n i, 0 ≤ q n i) (norm : ∀ n, HasSum (q n) 1) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, 0 < q n (X n x) →
      info μ (X n) x ≤ n + bits (q n (X n x)) := by
  let U := fun n : ℕ => {x | (2:ℝ)^n ≤ ratio μ (X n) (q n) x}
  have small (n : ℕ) : μ.real (U n) ≤ (1/2:ℝ)^n := by
    obtain ⟨i,e⟩ := ratio_estimate μ (X n) (nonneg n) (norm n).summable 1 (norm n).tsum_eq.le
    have z := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun x => div_nonneg (nonneg n _) (nn μ (X n) _)) i ((2:ℝ)^n)
    rw [div_pow,one_pow,le_div_iff₀ (by positivity),mul_comm]
    exact z.trans e
  have away : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ U n := by
    apply ae_eventually_notMem
    have sm : Summable (fun n => μ.real (U n)) :=
      Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) small
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have eq := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) sm
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at eq
    rw [← eq]
    exact ENNReal.ofReal_ne_top
  filter_upwards [away,ae_all_iff.mpr (fun n => live μ (X n))] with x hx pos
  filter_upwards [hx] with n h
  intro p
  have e : q n (X n x) ≤ 2^n * mass μ (X n) (X n x) :=
    (div_le_iff₀ (pos n)).mp (le_of_not_ge h)
  have z := bits_le p e
  rw [bits_mul (by positivity) (pos n),bits,Real.log_pow,neg_div,
    mul_div_cancel_right₀ _ log_two_pos.ne'] at z
  unfold info
  linarith only [z]

end

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (ν : Measure A) [IsProbabilityMeasure ν]

def charge (x : Path A) := bits (ν.real {x 0})

theorem initial_price (pos : ∀ i, ν {i} ≠ 0) (n : ℕ) (x : Path A) :
    0 < (draw ν n).real {chunk n x} ∧
    bits ((draw ν n).real {chunk n x}) = Drift.total (shift 1) (charge ν) n x := by
  have e (j : ℕ) (y : Path A) : (draw ν j).real {chunk j y} =
      (weight (fun i => ν {i}) (chunk j y)).toReal := by
    have t := draw_atom ν (chunk j y)
    rw [length_chunk] at t
    exact congrArg ENNReal.toReal t
  simp only [e]
  induction n generalizing x with
  | zero => simp [chunk,weight,bits,Drift.total]
  | succ n ih =>
    rw [WordInfo.first,weight,ENNReal.toReal_mul,Drift.step]
    have p := ENNReal.toReal_pos (pos (x 0)) (measure_ne_top _ _)
    have a := ih (shift 1 x)
    refine ⟨mul_pos p a.1,?_⟩
    rw [bits_mul p a.1,a.2,add_comm]
    rfl

variable {μ : Measure (Path A)} [IsProbabilityMeasure μ]

theorem cheap_words (erg : Ergodic (shift 1) μ)
    (pos : ∀ i, ν {i} ≠ 0) (i : Integrable (charge ν) μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      info μ (reading A n) x ≤ n * C := by
  have q : ∀ n, HasSum (fun w => (draw ν n).real {w}) 1 := fun n =>
    total (draw ν n) (Report.point measurable_id)
  have test := reference μ (reading A) (fun n w => (draw ν n).real {w})
    (fun _ _ => measureReal_nonneg) q
  have m : Measurable (charge ν) :=
    (measurable_of_countable (fun i => bits (ν.real {i}))).comp (measurable_pi_apply _)
  have nn (x : Path A) : 0 ≤ charge ν x := bits_nonneg measureReal_nonneg measureReal_le_one
  let C := ∫ x, charge ν x ∂μ
  have a : 0 ≤ C := integral_nonneg nn
  have u := Drift.point_upper erg m i nn (show C < C + 1 from by linarith)
  refine ⟨C+2, by linarith,?_⟩
  filter_upwards [test,u] with x hx h
  filter_upwards [hx,h] with n hn v
  have e := initial_price ν pos n x
  have z : info μ (reading A n) x ≤ n + bits ((draw ν n).real {chunk n x}) := hn e.1
  rw [e.2] at z
  linarith only [z,v]

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Report Phase

theorem skip (D : ℕ → ℝ)
    (fast : Tendsto (fun m : ℕ => bits (D m) / m) atTop atTop)
    (C : ℝ) (cp : 0 < C) (a : ℝ) (ha : 0 < a) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, N ≤ m ∧ D m < period n ∧ m * C < a*n := by
  let δ := a / (2*C)
  have dp : 0 < δ := by unfold δ; positivity
  let u := fun n : ℕ => ⌊δ * n⌋₊
  have grow : Tendsto u atTop atTop := tendsto_nat_floor_mul_atTop _ dp
  have lim : Tendsto (fun n => (u n : ℝ)/n) atTop (𝓝 δ) :=
    (tendsto_nat_floor_mul_div_atTop dp.le).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually (eventually_ge_atTop N),
    lim.eventually (lt_mem_nhds (half_lt_self dp)),
    (fast.comp grow).eventually (eventually_gt_atTop (2/δ)),
    eventually_gt_atTop 0,grow.eventually (eventually_gt_atTop 0)] with n hn lo hi np mp
  have p : 0 < (n:ℝ) := by positivity
  have m : 0 < (u n:ℝ) := by positivity
  refine ⟨u n,hn,?_,?_⟩
  · have lt := mul_lt_mul_of_pos_right hi (show 0 < (u n:ℝ)/n by positivity)
    have low : 1 < (2/δ) * ((u n:ℝ)/n) := by
      have e := (lt_div_iff₀ p).mp lo
      field_simp
      linarith
    have high := low.trans lt
    change 1 < bits (D (u n)) / (u n : ℝ) * ((u n:ℝ)/n) at high
    rw [← mul_div_assoc,div_mul_cancel₀ _ m.ne',lt_div_iff₀ p,one_mul] at high
    by_contra! h
    have e := bits_le (period_pos n) h
    rw [period,Angles.bits_tolerance] at e
    exact high.not_ge e
  have hi' : (u n:ℝ) ≤ δ*n := Nat.floor_le (by positivity)
  have e : δ*C*n = a*n/2 := by unfold δ; field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hi' cp.le,e,mul_pos ha p]

variable {A X : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure (Path A)} [IsProbabilityMeasure μ]

/-- Superexponentially small cylinders plus an almost-sure linear
upper bound on prefix information imply exact dimension zero. -/
theorem zero_dimension {Y : Path A → X} (m : Measurable Y)
    (D : Path A → ℕ → ℝ)
    (cover : ∀ x n y, chunk n y = chunk n x → dist (Y y) (Y x) ≤ D x n)
    (fast : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => bits (D x n) / n) atTop atTop)
    (cheap : ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, info μ (reading A n) x ≤ n*C) :
    Ball.Hausdorff (μ.map Y) 0 := by
  obtain ⟨C,hC,good⟩ := cheap
  haveI : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map m.aemeasurable
  apply Density.complete
  apply (ae_map_iff m.aemeasurable (Ball.measurable_dyadic _ _)).mpr
  have s : ∀ᵐ x ∂μ, Y x ∈ (μ.map Y).support := ae_of_ae_map m.aemeasurable
    (show ∀ᵐ y ∂μ.map Y, y ∈ (μ.map Y).support from Measure.support_mem_ae)
  have live_words := ae_all_iff.mpr fun n => Report.live μ (reading A n)
  filter_upwards [fast,good,s,live_words] with x hx c sup lx
  obtain ⟨N,cut⟩ := eventually_atTop.mp c
  have live := fun n => Density.support_open sup _ (period_pos n)
  refine ⟨live,tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    (div_nonneg (bits_nonneg (live n).le measureReal_le_one) (Nat.cast_nonneg _)),?_⟩⟩
  intro a ha
  filter_upwards [skip (D x) hx C hC a ha N,eventually_gt_atTop 0] with n hn hp
  obtain ⟨k,hk,hb,w⟩ := hn
  have le : Report.mass μ (reading A k) (chunk k x) ≤ (μ.map Y).real (ball (Y x) (period n)) := by
    rw [Report.mass,show (μ.map Y).real (ball (Y x) (period n)) = ((μ.map Y) (ball (Y x) (period n))).toReal from rfl,Measure.map_apply m measurableSet_ball]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact measure_mono (fun y hy => mem_ball.mpr ((cover x k y hy).trans_lt hb))
  apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  exact ((bits_le (lx k) le).trans (cut k hk)).trans_lt w

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Drift

variable {A X : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure (Path A)} [IsProbabilityMeasure μ]

/-- No splicing, trivial-intersection assumption or independent
tail is needed at infinite mean. The bound may depend on the path. -/
theorem collapse (erg : Ergodic (shift 1) μ)
    {ν : Measure A} [IsProbabilityMeasure ν]
    (pos : ∀ i, ν {i} ≠ 0) (ent : Integrable (charge ν) μ)
    {Y : Path A → X} (m : Measurable Y) {R : ℝ} (rp : 0 < R)
    (bounded : ∀ x y, dist (Y y) (Y x) ≤ R)
    {L : Path A → ℝ} (ml : Measurable L) (nn : ∀ x, 0 ≤ L x)
    (inf : ¬ Integrable L μ)
    (scale : ∀ x y : Path A, y 0 = x 0 → dist (Y y) (Y x) ≤
      Real.exp (-L x) * dist (Y (shift 1 y)) (Y (shift 1 x))) :
    Ball.Hausdorff (μ.map Y) 0 := by
  let D := fun x n => Real.exp (Real.log R - total (shift 1) L n x)
  apply zero_dimension m D _ _ (cheap_words ν erg pos ent)
  · intro x n y h
    induction n generalizing x y with
    | zero =>
      simp only [D,total,Finset.range_zero,Finset.sum_empty,sub_zero,Real.exp_log rp]
      exact bounded x y
    | succ n ih =>
      rw [WordInfo.first,WordInfo.first,List.cons.injEq] at h
      refine (scale x y h.1).trans ((mul_le_mul_of_nonneg_left
        (ih _ _ h.2) (Real.exp_pos _).le).trans_eq ?_)
      unfold D
      rw [← Real.exp_add,Drift.step]
      congr 1
      ring
  filter_upwards [escape erg ml nn inf] with x hx
  apply Filter.tendsto_atTop.2
  intro a
  have small := tendsto_const_div_atTop_nhds_zero_nat (Real.log R)
  filter_upwards [hx.eventually (eventually_ge_atTop (a*Real.log 2 + 1)),
    small.eventually (gt_mem_nhds zero_lt_one)] with n hn e
  dsimp only [D]
  rw [bits,Real.log_exp,div_right_comm,le_div_iff₀ log_two_pos,neg_sub,sub_div]
  linarith only [hn,e]

theorem infinite_cost (erg : Ergodic (shift 1) μ)
    (pos : ∀ i, μ {x | x 0 = i} ≠ 0)
    (entropy : Integrable (fun x => bits (μ.real {y | y 0 = x 0})) μ)
    {Y : Path A → X} (m : Measurable Y) {R : ℝ} (rp : 0 < R)
    (bounded : ∀ x y, dist (Y y) (Y x) ≤ R)
    {L : Path A → ℝ} (ml : Measurable L) (nn : ∀ x, 0 ≤ L x)
    (inf : ¬ Integrable L μ)
    (scale : ∀ x y : Path A, y 0 = x 0 → dist (Y y) (Y x) ≤
      Real.exp (-L x) * dist (Y (shift 1 y)) (Y (shift 1 x))) :
    Ball.Hausdorff (μ.map Y) 0 := by
  let ν := μ.map (fun x => x 0)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map
    (measurable_pi_apply _).aemeasurable
  have eq (i : A) : ν {i} = μ {x | x 0 = i} :=
    Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)
  apply collapse erg (ν := ν) (fun i => by rw [eq]; exact pos i) _ m rp bounded ml nn inf scale
  refine entropy.congr (ae_of_all μ fun x => ?_)
  simp only [charge,Measure.real,eq]

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open Drift

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} {B : Set Ω}

theorem visit (erg : Ergodic T μ) (m : MeasurableSet B) (p : 0 < μ.real B) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, n ≤ k ∧ k < 2*n ∧ T^[k] x ∈ B := by
  let g := B.indicator (fun _ => (1:ℝ))
  have mg : Measurable g := measurable_const.indicator m
  have ig : Integrable g μ := (integrable_const _).indicator m
  have a : (∫ x, g x ∂μ) = μ.real B := by
    rw [show g = B.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator m,
      setIntegral_const,smul_eq_mul,mul_one]
  have hi := point_upper erg mg ig (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (show (∫ x, g x ∂μ) < μ.real B * (5/4) by linarith only [a,p])
  have lg : ∀ x, g x ≤ 1 := by
    intro x
    by_cases h : x ∈ B <;> simp [g,h]
  have lo := point_lower erg mg ig lg
    (show μ.real B * (3/4) < ∫ x, g x ∂μ by linarith only [a,p])
  filter_upwards [hi,lo] with x h u
  obtain ⟨N,v⟩ := eventually_atTop.mp u
  filter_upwards [h,eventually_ge_atTop N,eventually_gt_atTop 0] with n hn long pos
  by_contra! bad
  have eq : total T g (2*n) x = total T g n x := by
    rw [two_mul,total,Finset.sum_range_add]
    have z : ∑ j ∈ Finset.range n, g (T^[n+j] x) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact Set.indicator_of_notMem (bad (n+j) (by omega)
        (by have := Finset.mem_range.mp hj; omega)) _
    rw [z,add_zero]
    rfl
  have e := v (2*n) (by omega)
  rw [eq, Nat.cast_mul, Nat.cast_ofNat] at e
  nlinarith only [hn,e,mul_pos (Nat.cast_pos.mpr pos : 0 < (n:ℝ)) p]

theorem signed_escape (erg : Ergodic T μ) {L : Ω → ℝ}
    (ml : Measurable L)
    (neg : Integrable (fun x => max (-L x) 0) μ) (inf : ¬ Integrable L μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => total T L n x / n) atTop atTop := by
  let V := fun x => max (-L x) 0
  let U := fun x => L x + V x
  have nv : Measurable V := ml.neg.max measurable_const
  have nn (x) : 0 ≤ U x := by
    unfold U V
    linarith only [le_max_left (-L x) 0]
  have big : ¬ Integrable U μ := by
    intro i
    apply inf
    exact (i.sub neg).congr (ae_of_all _ fun x => add_sub_cancel_right _ _)
  let C := (∫ x, V x ∂μ) + 1
  have small := point_upper erg nv neg (fun _ => le_max_right _ _)
    (show (∫ x, V x ∂μ) < C from lt_add_one _)
  filter_upwards [escape erg (ml.add nv) nn big, small] with x hx u
  apply Filter.tendsto_atTop.2
  intro a
  filter_upwards [hx.eventually (eventually_ge_atTop (a+C)),u,eventually_gt_atTop 0]
    with n h b pos
  have ep : 0 < (n:ℝ) := by positivity
  have eq : total T (fun x => L x + V x) n x = total T L n x + total T V n x := by
    simp [total,Finset.sum_add_distrib]
  rw [le_div_iff₀ ep,eq] at h
  rw [le_div_iff₀ ep]
  linarith only [h,b]

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Report Phase

/-- At arbitrary fine metric scales one can wait for a visit before
using the small cylinder. No estimate for the tail of a return time. -/
lemma visit_scale (H : ℕ → Prop) (D : ℕ → ℝ)
    (rate : Tendsto (fun n : ℕ => bits (D n) / n) atTop atTop)
    (visit : ∀ᶠ n : ℕ in atTop, ∃ k, n ≤ k ∧ k < 2*n ∧ H k)
    (C : ℝ) (cp : 0 < C) (a : ℝ) (ha : 0 < a) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, N ≤ k ∧ H k ∧ D k < period n ∧ k*C < a*n := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp visit
  choose u hu using fun n => hM (max n M) (le_max_right _ _)
  have big (n : ℕ) : n ≤ u n := (le_max_left _ _).trans (hu n).1
  have grow : Tendsto u atTop atTop := tendsto_atTop_mono big tendsto_id
  have fast : Tendsto (fun n : ℕ => bits (D (u n)) / n) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro x
    filter_upwards [(rate.comp grow).eventually (eventually_ge_atTop (max x 0)),
      eventually_gt_atTop 0] with n hn np
    have mp : 0 < (u n:ℝ) := Nat.cast_pos.mpr (np.trans_le (big n))
    have e : max x 0 * u n ≤ bits (D (u n)) := (le_div_iff₀ mp).mp hn
    apply (le_max_left x 0).trans
    rw [le_div_iff₀ (Nat.cast_pos.mpr np)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (big n)) (le_max_right _ _)).trans e
  filter_upwards [skip (fun n => D (u n)) fast (2*C) (by positivity) a ha (max N M)]
    with n hn
  obtain ⟨m,hm,diam,size⟩ := hn
  have h := (hu m).2.1
  rw [max_eq_left ((le_max_right _ _).trans hm)] at h
  refine ⟨u m,((le_max_left _ _).trans hm).trans (big _),(hu m).2.2,diam,?_⟩
  have e : (u m : ℝ) < 2 * m := by exact_mod_cast h
  nlinarith only [mul_lt_mul_of_pos_right e cp,size]

variable {A X : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    {μ : Measure (Path A)} [IsProbabilityMeasure μ]

def partialWord (B : ℕ → Set (Path A)) (m : ∀ n, MeasurableSet (B n)) (n : ℕ) :=
  Report.point (g := fun x => if x ∈ B n then chunk n x else [])
    (Measurable.ite (m n) (meas_chunk n) (show Measurable (fun _ : Path A => ([] : List A)) from measurable_const))

theorem cheap_visit (B : ℕ → Set (Path A)) (m : ∀ n, MeasurableSet (B n))
    (cheap : ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, info μ (reading A n) x ≤ n*C) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      x ∈ B n → info μ (partialWord B m n) x ≤ n*C := by
  obtain ⟨C,p,h⟩ := cheap
  let q := fun n => mass μ (reading A n)
  have e := reference μ (partialWord B m) q (fun _ => nn _ _) (fun _ => total _ _)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h,e,ae_all_iff.mpr (fun n => live μ (reading A n))] with x hx a l
  filter_upwards [hx,a] with n hn v
  intro s
  have eq : partialWord B m n x = reading A n x := if_pos s
  rw [eq] at v
  have z : info μ (partialWord B m n) x ≤ n + info μ (reading A n) x := v (l n)
  linarith only [z,hn]

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem returns_zero {Y : Path A → X} (m : Measurable Y)
    (B : ℕ → Set (Path A)) (mb : ∀ n, MeasurableSet (B n))
    (visits : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∃ k, n ≤ k ∧ k < 2*n ∧ x ∈ B k)
    (D : Path A → ℕ → ℝ)
    (cover : ∀ᵐ x ∂μ, ∀ n, x ∈ B n → ∀ᵐ y ∂μ, y ∈ B n → chunk n y = chunk n x →
      dist (Y y) (Y x) ≤ D x n)
    (fast : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => bits (D x n) / n) atTop atTop)
    (cheap : ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, info μ (reading A n) x ≤ n*C) :
    Ball.Hausdorff (μ.map Y) 0 := by
  obtain ⟨C,hC,good⟩ := cheap_visit B mb cheap
  haveI : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map m.aemeasurable
  apply Density.complete
  apply (ae_map_iff m.aemeasurable (Ball.measurable_dyadic _ _)).mpr
  have s : ∀ᵐ x ∂μ, Y x ∈ (μ.map Y).support := ae_of_ae_map m.aemeasurable
    (show ∀ᵐ y ∂μ.map Y, y ∈ (μ.map Y).support from Measure.support_mem_ae)
  have live_words := ae_all_iff.mpr fun n => Report.live μ (partialWord B mb n)
  filter_upwards [fast,good,s,live_words,cover,visits] with x hx c sup lx cv hv
  obtain ⟨N,cut⟩ := eventually_atTop.mp c
  have live := fun n => Density.support_open sup _ (period_pos n)
  refine ⟨live,tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    (div_nonneg (bits_nonneg (live n).le measureReal_le_one) (Nat.cast_nonneg _)),?_⟩⟩
  intro a ha
  filter_upwards [visit_scale (fun k => x ∈ B k) (D x) hx hv C hC a ha (N+1),
    eventually_gt_atTop 0] with n hn hp
  obtain ⟨k,hk,hit,hb,w⟩ := hn
  let P := partialWord B mb k
  have le : Report.mass μ P (P x) ≤ (μ.map Y).real (ball (Y x) (period n)) := by
    simp only [Report.mass,Measure.real]
    rw [Measure.map_apply m measurableSet_ball]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [cv k hit] with y hy
    intro h
    change (if y ∈ B k then chunk k y else []) = (if x ∈ B k then chunk k x else []) at h
    rw [if_pos hit] at h
    by_cases yes : y ∈ B k
    · rw [if_pos yes] at h
      exact mem_ball.mpr ((hy yes h).trans_lt hb)
    rw [if_neg yes] at h
    have e := congrArg List.length h
    rw [List.length_nil,length_chunk] at e
    omega
  apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  exact ((bits_le (lx k) le).trans (cut k (by omega) hit)).trans_lt w

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Drift

variable {A X : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure (Path A)} [IsProbabilityMeasure μ] {Y : Path A → X} {L : Path A → ℝ}

omit [IsProbabilityMeasure μ] [Countable A] [MeasurableSingletonClass A] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] in
theorem steps (erg : Ergodic (shift 1) μ)
    (scale : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, y 0 = x 0 → dist (Y y) (Y x) ≤
      Real.exp (-L x) * dist (Y (shift 1 y)) (Y (shift 1 x))) (n : ℕ) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, chunk n y = chunk n x → dist (Y y) (Y x) ≤
      Real.exp (-total (shift 1) L n x) *
        dist (Y ((shift 1)^[n] y)) (Y ((shift 1)^[n] x)) := by
  have move {P : Path A → Prop} (a : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂μ, P (shift 1 x) := by
    apply ae_of_ae_map erg.toMeasurePreserving.measurable.aemeasurable (p := P)
    rw [erg.toMeasurePreserving.map_eq]
    exact a
  induction n with
  | zero =>
    exact ae_of_all _ fun x => ae_of_all _ fun y _ => by simp [total]
  | succ n ih =>
    filter_upwards [scale,move ih] with x e h
    filter_upwards [e,move h] with y a b
    intro same
    rw [WordInfo.first,WordInfo.first,List.cons.injEq] at same
    refine (a same.1).trans ((mul_le_mul_of_nonneg_left (b same.2) (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc,← Real.exp_add,Drift.step,neg_add,add_comm (-L x),
      Function.iterate_succ_apply,Function.iterate_succ_apply]

/-- Unbounded observations, and expansion with integrable logarithmic
cost, are allowed. The scale inequality is only required almost surely
for a pair of independently drawn paths with the same initial symbol. -/
theorem terminal (erg : Ergodic (shift 1) μ)
    (pos : ∀ i, μ {x | x 0 = i} ≠ 0)
    (entropy : Integrable (fun x => bits (μ.real {y | y 0 = x 0})) μ)
    (m : Measurable Y) (ml : Measurable L)
    (neg : Integrable (fun x => max (-L x) 0) μ) (inf : ¬ Integrable L μ)
    (scale : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, y 0 = x 0 → dist (Y y) (Y x) ≤
      Real.exp (-L x) * dist (Y (shift 1 y)) (Y (shift 1 x))) :
    Ball.Hausdorff (μ.map Y) 0 := by
  let ν := μ.map (fun x => x 0)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map
    (measurable_pi_apply _).aemeasurable
  have eq (i : A) : ν {i} = μ {x | x 0 = i} :=
    Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)
  have fee : Integrable (charge ν) μ := by
    refine entropy.congr (ae_of_all μ fun x => ?_)
    simp only [charge,Measure.real,eq]
  have cheap := cheap_words ν erg (fun i => by rw [eq]; exact pos i) fee
  haveI : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map m.aemeasurable
  obtain ⟨z,hz⟩ := (show ∀ᵐ y ∂μ.map Y, y ∈ (μ.map Y).support from Measure.support_mem_ae).exists
  let U := Y ⁻¹' ball z 1
  have hu : MeasurableSet U := m measurableSet_ball
  have live : 0 < μ.real U := by
    have h := Density.support_open hz 1 zero_lt_one
    simp only [Measure.real,Measure.map_apply m measurableSet_ball] at h
    exact h
  let B := fun n : ℕ => ((shift (A := A) 1)^[n]) ⁻¹' U
  have mb : ∀ n, MeasurableSet (B n) := fun n => (measurable_shift 1).iterate n hu
  let D := fun x n => Real.exp (Real.log 2 - total (shift 1) L n x)
  refine returns_zero m B mb (visit erg hu live) D ?_ ?_ cheap
  · filter_upwards [ae_all_iff.mpr (steps erg scale)] with x h
    intro n a
    filter_upwards [h n] with y e
    intro b same
    have hx : dist (Y ((shift 1)^[n] x)) z < 1 := mem_ball.mp a
    have hy : dist (Y ((shift 1)^[n] y)) z < 1 := mem_ball.mp b
    rw [dist_comm] at hx
    refine (e same).trans ?_
    dsimp only [D]
    rw [sub_eq_add_neg,add_comm,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (dist_triangle _ z _).trans (by linarith only [hx,hy])
  filter_upwards [signed_escape erg ml neg inf] with x hx
  apply Filter.tendsto_atTop.2
  intro a
  have small := tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
  filter_upwards [hx.eventually (eventually_ge_atTop (a*Real.log 2 + 1)),
    small.eventually (gt_mem_nhds zero_lt_one)] with n hn e
  dsimp only [D]
  rw [bits,Real.log_exp,div_right_comm,le_div_iff₀ log_two_pos,neg_sub,sub_div]
  linarith only [hn,e]

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts UniformMaps

variable {A X E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

section

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]

/-- This implication does not require that the dimension of E be one. -/
theorem iid_infinite (ν : Measure A) [IsProbabilityMeasure ν]
    (pos : ∀ i, ν {i} ≠ 0) (ent : Integrable (fun i => bits (ν.real {i})) ν)
    (g : SimInput A E) (u : Uniform g)
    (loss : ¬ Integrable (fun i => -Real.log (g.r i)) ν) :
    Ball.Hausdorff ((Line.independent ν).map g.Y) 0 := by
  obtain ⟨R,r,h⟩ := bounded u
  have m := initial_letter ν
  have info : Integrable (charge ν) (productSource ν).μ := m.integrable_comp_of_integrable ent
  let L := fun x : Path A => -Real.log (g.r (x 0))
  have ml : Measurable L := (measurable_of_countable (fun i => -Real.log (g.r i))).comp
    (measurable_pi_apply _)
  have inf : ¬ Integrable L (productSource ν).μ := fun i =>
    loss ((m.integrable_comp (measurable_of_countable _).aestronglyMeasurable).mp i)
  have nn : ∀ x, 0 ≤ L x := fun x => neg_nonneg.mpr (Real.log_nonpos
    (g.pos _).le (g.small _).le)
  refine collapse (productSource ν).erg pos info (UniformMaps.measurable u)
    (add_pos r r) ?_ ml nn inf ?_
  · intro x y
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (h y) (h x))
  · intro x y e
    rw [coded u y,coded u x,e,g.similarity]
    simp only [L,neg_neg,Real.exp_log (g.pos _),le_refl]

end

namespace Blocks

variable [Finite A] (d : Blocks A)
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : A → X → X} {c : E → X} {b : X → E}

theorem original_infinite
    (lf : ∀ i, LipschitzWith 1 (f i)) (lc : LipschitzWith 1 c) (lb : LipschitzWith 1 b)
    (stat : μ = d.t • μ.map (c ∘ b) + Measure.sum fun i => d.p i • μ.map (f i))
    (g : SimInput (List A) E) (u : Uniform g)
    (act : ∀ w y, g.f w y = b (branch f w (c y)))
    (loss : ¬ Integrable (fun w => -Real.log (g.r w)) d.law) :
    Ball.Hausdorff μ 0 := by
  have mf := fun i => (lf i).continuous.measurable
  have mc := lc.continuous.measurable
  have mb := lb.continuous.measurable
  have projected := law_eq d mf mc mb stat g u act
  have hd := iid_infinite d.law
    (fun w => by rw [d.law_atom]; exact (d.mass_pos w).ne') d.entropy g u loss
  rw [← projected] at hd
  rw [← Measure.map_map mc mb] at stat
  haveI : IsProbabilityMeasure (μ.map b) := Measure.isProbabilityMeasure_map mb.aemeasurable
  refine transfer lb ?_ d.mass_pos d.mass_fin rfl (expand d mf mc stat) hd.pointwise
  intro w
  simpa only [one_mul] using (branch_lip lf w).comp lc

end Blocks

end CutOverlaps.History.Junction.ReturnPlane
end
