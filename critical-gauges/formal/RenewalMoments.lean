import RenewalDraws
import RenewalReading

/-! First and second moments of the return clock and endpoint bounds. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

variable {A : Type*}

theorem cases_sum (F : Option A → ℝ≥0∞) : ∑' i, F i = F none + ∑' i, F (some i) := by
  let e : Unit ⊕ A ≃ Option A :=
    ⟨Sum.elim (fun _ => none) some, (fun s => s.elim (.inl ()) .inr),
      fun i => by cases i <;> rfl, fun i => by cases i <;> rfl⟩
  rw [← e.tsum_eq F,ENNReal.summable.tsum_sum ENNReal.summable]
  simp [e]

namespace Blocks

variable (d : Blocks A)

def prob : Option A → ℝ≥0∞
  | none => d.t
  | some i => d.p i

def raw : Measure (Option A) := Measure.sum fun a => d.prob a • Measure.dirac a

instance raw_prob : IsProbabilityMeasure d.raw where
  measure_univ := by
    rw [raw, Measure.sum_apply _ MeasurableSet.univ,cases_sum]
    simpa [prob,Measure.smul_apply] using d.total

theorem raw_atom (a : Option A) : d.raw {a} = d.prob a := by
  rw [raw,Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single a]
  · simp [Measure.smul_apply]
  intro j hj
  simp [Measure.smul_apply,hj]

variable [Countable A]

/-- Expose one emitted letter. A non-marker leaves the run count
unchanged and the suffix of its run has the starting law. -/
theorem emit_cons (k : ℕ) (F : List (Option A) → ℝ≥0∞) :
    (∫⁻ z, F (emit z) ∂draw d.law (k+1)) =
      d.t * (∫⁻ z, F (none :: emit z) ∂draw d.law k) +
        ∑' i, d.p i * ∫⁻ z, F (some i :: emit z) ∂draw d.law (k+1) := by
  rw [draw_sum,lists]
  congr 1
  · rw [law_atom,show d.mass [] = d.t from one_mul _]
    rfl
  apply tsum_congr
  intro i
  rw [draw_sum, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro w
  rw [law_atom,law_atom,mass_cons,mul_assoc]
  rfl

/-- With at least n runs available, the first n emitted letters have
the original product law. No random-time independence is an input. -/
theorem fill (n k : ℕ) (long : n ≤ k) (F : List (Option A) → ℝ≥0∞) :
    (∫⁻ z, F ((emit z).take n) ∂draw d.law k) = ∫⁻ w, F w ∂draw d.raw n := by
  induction n generalizing k F with
  | zero =>
    have e : ∀ᵐ w ∂draw d.raw 0, w = [] :=
      (size_draw d.raw _).mono fun _ hw => List.length_eq_zero_iff.mp hw
    refine Eq.trans ?_ (lintegral_congr_ae (e.mono fun w hw => congrArg F hw)).symm
    simp
  | succ n ih =>
    obtain _ | k := k
    · omega
    rw [d.emit_cons k (fun w => F (w.take (n+1))),draw_sum,cases_sum]
    simp only [raw_atom,prob,List.take_succ_cons]
    rw [ih k (by omega) (fun w => F (none :: w))]
    congr 1
    apply tsum_congr
    intro i
    rw [ih (k+1) (by omega) (fun w => F (some i :: w))]

theorem raw_preserving (n k : ℕ) (long : n ≤ k) :
    MeasurePreserving (fun z => (emit z).take n) (draw d.law k) (draw d.raw n) := by
  refine ⟨measurable_of_countable _,?_⟩
  apply Measure.ext_of_lintegral
  intro F m
  rw [lintegral_map m (measurable_of_countable _)]
  exact d.fill n k long F

end Blocks

end Renewal
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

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

end Renewal
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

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

end Renewal
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace Renewal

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

end Renewal
end
