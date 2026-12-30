import ReturnPlane.Names

/-! # Lengths, overshoots and the first two moments -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

variable {A : Type*}

namespace Blocks

variable (d : Blocks A)

def q := ∑' i, d.p i

theorem unit_split : d.t + d.q = 1 := d.total

theorem q_fin : d.q ≠ ∞ := d.short.ne_top

variable [Countable A]

def mean (j : ℕ) (F : ℕ → ℝ≥0∞) :=
  ∫⁻ z, F (emit z).length ∂draw d.law j

theorem mean_step (j : ℕ) (F : ℕ → ℝ≥0∞) :
    d.mean (j+1) F = d.t * d.mean j (fun l => F (l+1)) +
      d.q * d.mean (j+1) (fun l => F (l+1)) := by
  have eq := d.emit_cons j (fun v => F v.length)
  simp only [List.length_cons,ENNReal.tsum_mul_right] at eq
  exact eq

theorem split_mean (j : ℕ) (F G : ℕ → ℝ≥0∞) :
    d.mean j (fun n => F n + G n) = d.mean j F + d.mean j G :=
  lintegral_add_left (measurable_of_countable _) _

theorem at_zero (F : ℕ → ℝ≥0∞) : d.mean 0 F = F 0 := by
  have h : ∀ᵐ z ∂draw d.law 0, F (emit z).length = F 0 := by
    filter_upwards [size_draw d.law 0] with z hz
    rw [List.length_eq_zero_iff.mp hz]
    rfl
  rw [mean,lintegral_congr_ae h]
  simp

theorem const_mean (j : ℕ) (K : ℝ≥0∞) : d.mean j (fun _ => K) = K := by
  simp [mean]

theorem increase (j : ℕ) (F G : ℕ → ℝ≥0∞) (fin : ∀ n, F n ≠ ∞)
    (step : ∀ n, F (n+1) ≤ F n + G n) :
    d.t * d.mean (j+1) F ≤ d.t * (d.mean j F + d.mean j G) + d.q * d.mean (j+1) G := by
  have cut (K : ℝ≥0∞) (fk : K ≠ ∞) :
      d.t * d.mean (j+1) (fun n => min (F n) K) ≤
        d.t * (d.mean j F + d.mean j G) + d.q * d.mean (j+1) G := by
    let B := fun n => min (F n) K
    have bf : d.mean (j+1) B ≠ ∞ :=
      ne_top_of_le_ne_top fk ((lintegral_mono fun _ => min_le_right _ _).trans_eq
        (d.const_mean (j+1) K))
    have first : d.mean j (fun n => B (n+1)) ≤ d.mean j F + d.mean j G := by
      rw [← split_mean]
      exact lintegral_mono fun _ => (min_le_left _ _).trans (step _)
    have rest : d.mean (j+1) (fun n => B (n+1)) ≤ d.mean (j+1) G + d.mean (j+1) B := by
      rw [add_comm (d.mean (j+1) G),← split_mean]
      apply lintegral_mono
      intro z
      dsimp only [B]
      rcases le_total (F (emit z).length) K with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (step _)
      rw [min_eq_right h]
      exact (min_le_right _ _).trans le_self_add
    apply ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top d.q_fin bf)
    change d.t * d.mean (j+1) B + d.q * d.mean (j+1) B ≤ _
    rw [← add_mul,unit_split,one_mul,add_assoc,← mul_add]
    conv_lhs => rw [d.mean_step j B]
    exact add_le_add (mul_le_mul_of_nonneg_left first (zero_le _))
      (mul_le_mul_of_nonneg_left rest (zero_le _))
  unfold mean
  rw [lintegral_countable',← ENNReal.tsum_mul_left,ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let K := s.sup fun z => F (emit z).length
  have fk : K ≠ ∞ := ne_of_lt ((Finset.sup_lt_iff (bot_lt_top : (⊥:ℝ≥0∞) < ⊤)).mpr
    fun z _ => lt_top_iff_ne_top.mpr (fin (emit z).length))
  refine le_trans ?_ (cut K fk)
  rw [mean,lintegral_countable',← ENNReal.tsum_mul_left]
  apply le_trans _ (ENNReal.sum_le_tsum s)
  refine le_of_eq (Finset.sum_congr rfl fun z hz => ?_)
  rw [min_eq_left (show F (emit z).length ≤ K from Finset.le_sup
    (f := fun a => F (emit a).length) hz)]

theorem gain_eq (j : ℕ) (F G : ℕ → ℝ≥0∞) (fin : ∀ n, F n ≠ ∞)
    (step : ∀ n, F (n+1) = F n + G n) :
    d.t * d.mean (j+1) F = d.t * (d.mean j F + d.mean j G) + d.q * d.mean (j+1) G := by
  apply le_antisymm (d.increase j F G fin (fun n => (step n).le))
  by_cases h : d.mean (j+1) F = ∞
  · rw [h, ENNReal.mul_top d.mark.ne']
    exact le_top
  apply ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top d.q_fin h)
  rw [← add_mul, unit_split,one_mul]
  conv_rhs => rw [d.mean_step j F]
  simp only [step, split_mean, mul_add]
  exact le_of_eq (by ring)

end Blocks

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

variable {A : Type*} [Countable A]
namespace Blocks
variable (d : Blocks A)

theorem first_moment (j : ℕ) : d.t * d.mean j (fun n => n) = j := by
  induction j with
  | zero => simp [at_zero]
  | succ j ih =>
    have eq := d.gain_eq j (fun n => n) (fun _ => 1) (fun _ => by finiteness)
      (fun n => Nat.cast_succ _)
    rw [eq,const_mean,const_mean,mul_add,ih,mul_one,mul_one,add_assoc,unit_split,Nat.cast_succ]

theorem increment_mean (j : ℕ) :
    d.mean j (fun n => 2*n + 1) = 2 * d.mean j (fun n => n) + 1 := by
  rw [d.split_mean j (fun n => 2*n) (fun _ => 1),const_mean]
  unfold mean
  rw [lintegral_const_mul _ (measurable_of_countable _)]

theorem square_moment (j : ℕ) :
    d.t ^ 2 * d.mean j (fun n => (n : ℝ≥0∞)^2) = j * (j + d.q) := by
  induction j with
  | zero => simp [at_zero]
  | succ j ih =>
    let M := fun l => d.mean l (fun n => (n : ℝ≥0∞)^2)
    let N := fun l => d.mean l (fun n => (n : ℝ≥0∞))
    have eq := d.gain_eq j (fun n => (n : ℝ≥0∞)^2) (fun n => 2*n + 1)
      (fun _ => by finiteness) (fun n => by simp only [Nat.cast_succ]; ring)
    rw [increment_mean,increment_mean] at eq
    change d.t ^ 2 * M (j+1) = _
    calc
      _ = d.t * (d.t * (M j + (2*N j+1)) + d.q * (2*N (j+1)+1)) := by
        rw [sq,mul_assoc,show d.t * M (j+1) = _ from eq]
      _ = d.t ^ 2 * M j + 2*d.t*(d.t * N j) + 2*d.q*(d.t * N (j+1)) +
          d.t*(d.t+d.q) := by ring
      _ = j * (j + d.q) + 2*d.t*j + 2*d.q*(↑(j+1:ℕ)) + d.t*1 := by
        rw [show d.t ^ 2 * M j = _ from ih, show d.t * N j = _ from d.first_moment j,
          show d.t * N (j+1) = _ from d.first_moment (j+1), unit_split]
      _ = j * (j + d.q) + 2*(d.t+d.q)*j + (d.t+d.q) + d.q := by
        rw [Nat.cast_succ]
        ring
      _ = _ := by rw [unit_split,Nat.cast_succ]; ring

theorem mean_finite (j : ℕ) : d.mean j (fun n => n) ≠ ∞ := by
  intro h
  have a := d.first_moment j
  rw [h,ENNReal.mul_top d.mark.ne'] at a
  exact (ENNReal.natCast_ne_top _) a.symm

theorem square_finite (j : ℕ) : d.mean j (fun n => (n : ℝ≥0∞)^2) ≠ ∞ := by
  intro h
  have a := d.square_moment j
  rw [h, ENNReal.mul_top (pow_ne_zero _ d.mark.ne')] at a
  have fin := d.q_fin
  exact (show (j : ℝ≥0∞) * (j + d.q) ≠ ∞ from by finiteness) a.symm

end Blocks

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

variable {A : Type*}

lemma weight_append (p : A → ℝ≥0∞) (u v : List A) :
    weight p (u ++ v) = weight p u * weight p v := by
  induction u with
  | nil => simp [weight]
  | cons i u ih => simp [weight, ih, mul_assoc]

lemma weight_reverse (p : A → ℝ≥0∞) (v : List A) :
    weight p v.reverse = weight p v := by
  induction v with
  | nil => rfl
  | cons i v ih => simp [weight_append,weight,ih,mul_comm]

section
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    (p : Measure A) [IsProbabilityMeasure p]

theorem draw_atom (v : List A) :
    draw p v.length {v} = weight (fun i => p {i}) v := by
  induction v with
  | nil =>
    have h : ∀ᵐ w ∂draw p 0, w ∈ ({[]} : Set (List A)) :=
      (size_draw p 0).mono fun _ hw => List.length_eq_zero_iff.mp hw
    have eq : ({[]} : Set (List A)) =ᵐ[draw p 0] univ := by
      filter_upwards [h] with x hx using propext ⟨fun _ => trivial, fun _ => hx⟩
    exact (measure_congr eq).trans measure_univ
  | cons i v ih =>
    have pre : Function.uncurry List.cons ⁻¹' {i :: v} = ({i} : Set A) ×ˢ {v} := by
      ext ⟨j,w⟩
      simp [Function.uncurry]
    rw [List.length_cons,draw_cons,Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _),pre,Measure.prod_prod,ih,weight]

theorem backwards (n : ℕ) :
    MeasurePreserving List.reverse (draw p n) (draw p n) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton fun v => ?_⟩
  have pre : List.reverse ⁻¹' {v} = {v.reverse} := by
    ext u
    simp only [mem_preimage,mem_singleton_iff]
    constructor <;> rintro rfl <;> simp
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),pre]
  by_cases h : v.length = n
  · have a := draw_atom p v.reverse
    rw [List.length_reverse,h,weight_reverse] at a
    rw [a,← h,draw_atom]
  have zero (w : List A) (hw : w.length ≠ n) : draw p n {w} = 0 := by
    apply measure_mono_null _ (ae_iff.mp (size_draw p n))
    rintro _ rfl
    exact hw
  rw [zero _ (by simpa),zero _ h]

end

namespace Blocks
variable [Countable A] (d : Blocks A)

/-- Cost of the initial unmarked run, cut off at the observation time. -/
theorem edge (n : ℕ) : d.t * (∫⁻ v, ((headRun v).length : ℝ≥0∞) ∂draw d.raw n) ≤ d.q := by
  induction n with
  | zero =>
    have h : ∀ᵐ v ∂draw d.raw 0, ((headRun v).length : ℝ≥0∞) = 0 := by
      filter_upwards [size_draw d.raw 0] with v hv
      simp [List.length_eq_zero_iff.mp hv,headRun]
    rw [lintegral_congr_ae h]
    simp
  | succ n ih =>
    rw [draw_sum,cases_sum]
    simp only [raw_atom,prob,headRun,List.length_nil,Nat.cast_zero,
      lintegral_zero,mul_zero,zero_add,List.length_cons,Nat.cast_succ,
      lintegral_add_right _ (measurable_const),lintegral_const,measure_univ,mul_one,
      ENNReal.tsum_mul_right]
    rw [show (∑' i, d.p i) = d.q from rfl, mul_left_comm d.t d.q, mul_add,mul_one]
    exact (mul_le_mul_of_nonneg_left (add_le_add ih (le_refl d.t)) (zero_le d.q)).trans_eq
      (by rw [add_comm d.q d.t,d.unit_split,mul_one])

theorem trailing (n : ℕ) : d.t * (∫⁻ v, (lag v : ℝ≥0∞) ∂draw d.raw n) ≤ d.q := by
  have a := d.edge n
  have e := backwards d.raw n
  conv at a =>
    lhs
    arg 2
    arg 1
    rw [← e.map_eq]
  rw [lintegral_map (measurable_of_countable _) e.measurable] at a
  exact a

end Blocks

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

variable {A X : Type*}

theorem size_integral [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (μ : Measure X) (k : X → ℕ) (h : (∫⁻ x, (k x : ℝ≥0∞) ∂μ) ≠ ∞) :
    Integrable (fun x => (k x : ℝ)) μ ∧
    (∫ x, (k x : ℝ) ∂μ) = (∫⁻ x, (k x : ℝ≥0∞) ∂μ).toReal := by
  have m := (measurable_of_countable (fun x => (k x : ℝ))).aestronglyMeasurable (μ := μ)
  have a : 0 ≤ᵐ[μ] (fun x => (k x : ℝ)) := ae_of_all _ fun x => Nat.cast_nonneg _
  refine ⟨⟨m,?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_ofReal a]
    simpa only [ENNReal.ofReal_natCast] using lt_top_iff_ne_top.mpr h
  rw [integral_eq_lintegral_of_nonneg_ae a m]
  simp

/-- A form of the mean deviation bound which does not divide until
the last step. -/
theorem deviation [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {p q j : ℝ} (hq : 0 ≤ q) (hj : 0 ≤ j)
    (S : X → ℝ) (i : Integrable S μ) (s : Integrable (fun x => S x ^ 2) μ)
    (mean : p * (∫ x, S x ∂μ) = j) (sq : p^2 * (∫ x, S x ^ 2 ∂μ) = j * (j+q))
    (n : ℝ) : p * (∫ x, |S x - n| ∂μ) ≤ Real.sqrt (j*q) + |j - p*n| := by
  let a := ∫ x, |S x - n| ∂μ
  have cost : Integrable (fun x => |S x - n|) μ := (i.sub (integrable_const n)).abs
  have low : 2*a*a ≤ (∫ x, S x ^ 2 ∂μ) - 2*n * (∫ x, S x ∂μ) + (n^2+a^2) := by
    have le : ∀ x, 2*a * |S x - n| ≤ S x ^ 2 - 2*n * S x + (n^2 + a^2) := by
      intro x
      nlinarith only [sq_nonneg (|S x - n| - a),sq_abs (S x - n)]
    have h := integral_mono (cost.const_mul (2*a))
      ((s.sub (i.const_mul (2*n))).add (integrable_const (n^2+a^2))) le
    simp only [Pi.add_apply,Pi.sub_apply] at h
    have isub : Integrable (fun x => S x ^ 2 - 2*n*S x) μ := s.sub (i.const_mul _)
    rw [integral_const_mul,integral_add isub (integrable_const _),
      integral_sub s (i.const_mul _),integral_const_mul,integral_const,
      probReal_univ,one_smul] at h
    exact h
  have h : (p*a)^2 ≤ j*q + (j-p*n)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left low (sq_nonneg p),sq,
      congrArg (fun u => p*n*u) mean]
  apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  refine h.trans ?_
  rw [add_sq,Real.sq_sqrt (mul_nonneg hj hq),sq_abs]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

def ticks (z : List (List A)) := ((emit z).length : ℝ)

namespace Blocks

variable (d : Blocks A)

def chance := d.t.toReal
def miss := d.q.toReal

theorem chance_pos : 0 < d.chance := ENNReal.toReal_pos d.mark.ne' d.t_fin
theorem miss_nn : 0 ≤ d.miss := ENNReal.toReal_nonneg

theorem chance_add : d.chance + d.miss = 1 := by
  rw [chance,miss,← ENNReal.toReal_add d.t_fin d.q_fin,unit_split,ENNReal.toReal_one]

variable [Countable A]

theorem duration_real (j : ℕ) : Integrable ticks (draw d.law j) ∧
    d.chance * (∫ z, ticks z ∂draw d.law j) = j := by
  have a := size_integral (draw d.law j) (fun z => (emit z).length) (d.mean_finite j)
  refine ⟨a.1,?_⟩
  unfold ticks
  rw [a.2,chance,← ENNReal.toReal_mul]
  exact (congrArg ENNReal.toReal (d.first_moment j)).trans (ENNReal.toReal_natCast _)

theorem square_real (j : ℕ) : Integrable (fun z => (ticks z)^2) (draw d.law j) ∧
    d.chance^2 * (∫ z, (ticks z)^2 ∂draw d.law j) = j * (j+d.miss) := by
  have e : (∫⁻ z, (((emit z).length ^ 2 : ℕ) : ℝ≥0∞) ∂draw d.law j) =
      d.mean j (fun n => (n : ℝ≥0∞)^2) := by simp [mean]
  have a := size_integral (draw d.law j) (fun z => (emit z).length ^ 2)
    (e.symm ▸ d.square_finite j)
  rw [e] at a
  simp only [Nat.cast_pow] at a
  unfold ticks
  refine ⟨a.1,?_⟩
  rw [a.2,chance,← ENNReal.toReal_pow,← ENNReal.toReal_mul,d.square_moment,
    ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) d.q_fin,ENNReal.toReal_natCast,miss]

theorem fluctuation (j n : ℕ) :
    d.chance * (∫ z, |ticks z - n| ∂draw d.law j) ≤
    Real.sqrt (j*d.miss) + |j - d.chance*n| :=
  deviation d.miss_nn (Nat.cast_nonneg j) ticks (d.duration_real j).1 (d.square_real j).1
    (d.duration_real j).2 (d.square_real j).2 n

theorem short_edge (n : ℕ) (f : List (Option A) → ℕ)
    (b : d.t * (∫⁻ v, (f v : ℝ≥0∞) ∂draw d.raw n) ≤ d.q) :
    Integrable (fun v => (f v : ℝ)) (draw d.raw n) ∧
    d.chance * (∫ v, (f v : ℝ) ∂draw d.raw n) ≤ d.miss := by
  have fin := ne_top_of_le_ne_top d.q_fin b
  have a := size_integral (draw d.raw n) f (fun e => fin (by rw [e,ENNReal.mul_top d.mark.ne']))
  refine ⟨a.1,?_⟩
  rw [a.2,chance,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono d.q_fin b

end Blocks

end CutOverlaps.History.Junction.ReturnPlane
end
