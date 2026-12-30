import ReturnPlane.Clock
import ReturnPlane.Names
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import ReturnPlane.Collapse
import ReturnPlane.Words

/-! # From return times to every deterministic time -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts
open scoped BoundedContinuousFunction

variable {A Ω : Type*} [Countable A] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Windows (W : ℕ → Ω → List A) (μ : Measure Ω) (law : ℕ → Measure (List A)) : Prop where
  read : ∀ n, MeasurePreserving (W n) μ (law n)
  agree : ∀ i j, i ≤ j → ∀ x, (W j x).take i = W i x

namespace Windows

variable {W : ℕ → Ω → List A} {law : ℕ → Measure (List A)}
  (h : Windows W μ law) (φ : ℕ → List A → ℝ)

include h in
omit [IsProbabilityMeasure μ] in
theorem measurable : Measurable (fun x n => φ n (W n x)) :=
  measurable_pi_lambda _ fun n => (measurable_of_countable _).comp (h.read n).measurable

include h in
theorem test (g : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (fun k => ∫ w, g (fun n => φ n (w.take n)) ∂law k) atTop
      (𝓝 (∫ z, g z ∂μ.map (fun x n => φ n (W n x)))) := by
  have m := h.measurable φ
  rw [integral_map_of_stronglyMeasurable m g.continuous.stronglyMeasurable]
  simp_rw [← copy_integral (h.read _) (fun w => g (fun n => φ n (w.take n)))]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) _
    (integrable_const _) (fun _ => ae_of_all _ fun _ => g.norm_coe_le_norm _)
  · refine ae_of_all _ fun x => (g.continuous.tendsto _).comp ?_
    apply tendsto_pi_nhds.mpr
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i] with k hk
    rw [h.agree i k hk]
  intro k
  exact ((measurable_of_countable (fun w => g (fun n => φ n (w.take n)))).comp
    (h.read k).measurable).aestronglyMeasurable

include h in
theorem equal {Δ : Type*} [MeasurableSpace Δ] {ν : Measure Δ} [IsProbabilityMeasure ν]
    {V : ℕ → Δ → List A} (k : Windows V ν law) :
    μ.map (fun x n => φ n (W n x)) = ν.map (fun x n => φ n (V n x)) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (h.measurable φ).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) (k.measurable φ).aemeasurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  exact fun g => tendsto_nhds_unique (h.test φ g) (k.test φ g)

include h in
theorem pass {Δ : Type*} [MeasurableSpace Δ] {ν : Measure Δ} [IsProbabilityMeasure ν]
    {V : ℕ → Δ → List A} (k : Windows V ν law)
    {Q : (ℕ → ℝ) → Prop} (m : MeasurableSet {z | Q z})
    (good : ∀ᵐ x ∂μ, Q (fun n => φ n (W n x))) :
    ∀ᵐ x ∂ν, Q (fun n => φ n (V n x)) := by
  apply ae_of_ae_map (k.measurable φ).aemeasurable (p := Q)
  rw [← h.equal φ k]
  exact (ae_map_iff (h.measurable φ).aemeasurable m).mpr good

end Windows

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

namespace BetweenReturns

variable {t : ℕ → ℕ} {c a : ℝ} {F : ℕ → ℝ}

/-- Reindex an average at one time step later, still dividing by
the old denominator. -/
theorem next_mean (r : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => F (n+1) / n) atTop (𝓝 a) := by
  have m := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add 1
  rw [add_zero] at m
  have h := (r.comp (tendsto_add_atTop_nat 1)).mul m
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,Nat.cast_succ]
  field_simp

/-- We only need a schedule that eventually crosses every time,
with at least one emitted letter per return. -/
theorem chosen (start : t 0 = 0) (long : ∀ k, k ≤ t k)
    (r : Tendsto (fun k : ℕ => (t k:ℝ) / k) atTop (𝓝 c)) :
    ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧
      (∀ n, t (g n) ≤ n ∧ n < t (g n+1)) ∧
      Tendsto (fun n : ℕ => (n:ℝ) / g n) atTop (𝓝 c) := by
  let g := fun n => Nat.findGreatest (fun j => t j ≤ n) n
  have grow : Tendsto g atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro i
    filter_upwards [eventually_ge_atTop (t i)] with n hn
    exact Nat.le_findGreatest ((long i).trans hn) hn
  have bracket (n) : t (g n) ≤ n ∧ n < t (g n+1) := by
    refine ⟨Nat.findGreatest_spec (P := fun j => t j ≤ n) (Nat.zero_le n) (by simpa only [start] using Nat.zero_le n),?_⟩
    by_contra! h
    have k : g n + 1 ≤ g n := Nat.le_findGreatest ((long _).trans h) h
    omega
  refine ⟨g,grow,bracket,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (r.comp grow) ((next_mean (F := fun n => t n) r).comp grow)
  · intro n
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (bracket n).1) (Nat.cast_nonneg _)
  intro n
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (bracket n).2.le) (Nat.cast_nonneg _)

theorem recover (start : t 0 = 0) (long : ∀ k, k ≤ t k) (pos : 0 < c)
    (clock : Tendsto (fun k : ℕ => (t k:ℝ) / k) atTop (𝓝 c))
    (mono : Monotone F) (r : Tendsto (fun k : ℕ => F (t k) / k) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => F n / n) atTop (𝓝 (a/c)) := by
  obtain ⟨g,grow,b,m⟩ := chosen start long clock
  have h := (r.comp grow).div m pos.ne'
  have u := ((next_mean (F := fun n => F (t n)) r).comp grow).div m pos.ne'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h u
  · filter_upwards [grow.eventually (eventually_gt_atTop 0)] with n hn
    change F (t (g n)) / (g n:ℝ) / ((n:ℝ)/g n) ≤ F n / n
    rw [div_div_div_cancel_right₀ (by positivity : (g n:ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right (mono (b n).1) (Nat.cast_nonneg _)
  filter_upwards [grow.eventually (eventually_gt_atTop 0)] with n hn
  change F n / n ≤ F (t (g n + 1)) / (g n:ℝ) / ((n:ℝ)/g n)
  rw [div_div_div_cancel_right₀ (by positivity : (g n:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (mono (b n).2.le) (Nat.cast_nonneg _)

theorem recover_infinite (start : t 0 = 0) (long : ∀ k, k ≤ t k) (pos : 0 < c)
    (clock : Tendsto (fun k : ℕ => (t k:ℝ) / k) atTop (𝓝 c))
    (mono : Monotone F) (r : Tendsto (fun k : ℕ => F (t k) / k) atTop atTop) :
    Tendsto (fun n : ℕ => F n / n) atTop atTop := by
  obtain ⟨g,grow,b,m⟩ := chosen start long clock
  have h := (r.comp grow).atTop_div_const (show 0 < c+1 by positivity)
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [grow.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ),
    m.eventually (gt_mem_nhds (lt_add_one c)),(r.comp grow).eventually
      (eventually_ge_atTop 0)] with n hn l k a
  change F (t (g n)) / (g n:ℝ) / (c+1) ≤ _
  change 0 ≤ F (t (g n)) / (g n:ℝ) at a
  apply le_trans (div_le_div_of_nonneg_left a (by positivity : 0 < (n:ℝ)/g n) k.le)
  rw [div_div_div_cancel_right₀ (by positivity : (g n:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (mono (b n).1) (Nat.cast_nonneg _)

end BetweenReturns

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Line

variable {I A : Type*}

structure Printed (I A : Type*) where
  print : List I → List A
  nil : print [] = []
  cat : ∀ a b, print (a ++ b) = print a ++ print b
  long : ∀ w, w.length ≤ (print w).length

namespace Printed

variable (P : Printed I A)

def full (n : ℕ) (x : Path I) := P.print (chunk n x)

def raw (n : ℕ) (x : Path I) := (P.full n x).take n

def time (x : Path I) (k : ℕ) := (P.full k x).length

lemma zero (x : Path I) : P.time x 0 = 0 := by
  simp [time,full,chunk,P.nil]

lemma elapsed (x : Path I) (k : ℕ) : k ≤ P.time x k :=
  (length_chunk k x).symm.le.trans (P.long _)

lemma prior (x : Path I) {a b : ℕ} (h : a ≤ b) :
    (P.full b x).take (P.time x a) = P.full a x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [full,chunk_add,P.cat,time]
  exact List.take_left

lemma agree (x : Path I) {a b : ℕ} (h : a ≤ b) :
    (P.raw b x).take a = P.raw a x := by
  rw [raw,raw,List.take_take,min_eq_left h]
  conv_rhs => rw [← P.prior x h]
  rw [List.take_take,min_eq_left (P.elapsed x a)]

lemma restore (x : Path I) (a : ℕ) : P.raw (P.time x a) x = P.full a x := by
  exact P.prior x (P.elapsed x a)

variable [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Measure I} [IsProbabilityMeasure q] {p : Measure A} [IsProbabilityMeasure p]

omit [Countable A] [MeasurableSingletonClass A] [IsProbabilityMeasure q] [IsProbabilityMeasure p] in
lemma windows (h : ∀ n, MeasurePreserving ((List.take n) ∘ P.print) (draw q n) (draw p n)) :
    Windows P.raw (independent q) (draw p) :=
  ⟨fun n => (h n).comp (show MeasurePreserving (chunk n) (independent q) (draw q n) from
    ⟨meas_chunk n,rfl⟩),fun _ _ a x => P.agree x a⟩

theorem original_windows (p : Measure A) :
    Windows (chunk (A := A)) (independent p) (draw p) := by
  refine ⟨fun n => ⟨meas_chunk n,rfl⟩,?_⟩
  intro i j ij x
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij
  rw [chunk_add]
  conv_lhs => arg 1; rw [← length_chunk i x]
  exact List.take_left

theorem transfer (h : ∀ n, MeasurePreserving ((List.take n) ∘ P.print) (draw q n) (draw p n))
    (F : List A → ℝ) (l : Filter ℝ) [l.IsCountablyGenerated] [l.IsMeasurablyGenerated]
    (e : ∀ᵐ x ∂independent q, Tendsto (fun n : ℕ => F (P.raw n x) / n) atTop l) :
    ∀ᵐ x ∂independent p, Tendsto (fun n : ℕ => F (chunk n x) / n) atTop l := by
  apply (P.windows h).pass (fun n w => F w / n) (original_windows p)
    (Q := fun z => Tendsto z atTop l) _ e
  exact measurableSet_tendsto l (f := fun n (x : ℕ → ℝ) => x n) measurable_pi_apply

end Printed

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Line Drift UniformMaps

variable {I : Type*}

def bill (a : I → ℝ) (w : List I) := (w.map a).sum

lemma bill_cons (a : I → ℝ) (i : I) (w : List I) :
    bill a (i::w) = a i + bill a w := by simp [bill]

lemma bill_path (a : I → ℝ) (x : Path I) (k : ℕ) :
    bill a (chunk k x) = total (shift 1) (fun w => a (w 0)) k x := by
  induction k generalizing x with
  | zero => simp [chunk,total,bill]
  | succ k ih =>
    rw [Nat.add_comm,chunk_add,chunk_one,List.singleton_append,bill_cons,ih,Nat.add_comm,
      Drift.step,add_comm, Nat.cast_one]

variable [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {q : Measure I} [IsProbabilityMeasure q] {a : I → ℝ}

lemma bill_average (nn : ∀ i, 0 ≤ a i) (it : Integrable a q) :
    ∀ᵐ x ∂independent q, Tendsto (fun k : ℕ => bill a (chunk k x) / k) atTop
      (𝓝 (∫ i, a i ∂q)) := by
  have m := initial_letter q
  have im := m.integrable_comp_of_integrable it
  have me := (measurable_of_countable a).comp m.measurable
  have r := Average.point (productSource q).erg me im (fun x => nn _)
  have v := copy_integral m a
  rw [← v]
  simp_rw [bill_path]
  exact r

lemma bill_infinite (nn : ∀ i, 0 ≤ a i) (it : ¬ Integrable a q) :
    ∀ᵐ x ∂independent q, Tendsto (fun k : ℕ => bill a (chunk k x) / k) atTop atTop := by
  have m := initial_letter q
  have inf : ¬ Integrable (fun x : Path I => a (x 0)) (productSource q).μ :=
    fun i => it ((m.integrable_comp (measurable_of_countable a).aestronglyMeasurable).mp i)
  simp_rw [bill_path]
  exact escape (productSource q).erg
    ((measurable_of_countable a).comp m.measurable) (fun _ => nn _) inf

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

open MobiusOverlaps.Cuts Line

namespace Printed
variable {A I : Type*} (P : Printed I A)

def count (i : I) : ℝ := (P.print [i]).length

lemma read_time (x : Path I) (k : ℕ) : (P.time x k : ℝ) = bill P.count (chunk k x) := by
  suffices h : ∀ w, ((P.print w).length : ℝ) = bill P.count w from h _
  intro w
  induction w with
  | nil => simp [P.nil,bill]
  | cons i w ih =>
    rw [bill_cons,← List.singleton_append, P.cat, List.length_append, Nat.cast_add,ih]
    rfl

def charged (F : List A → ℝ) (a : I → ℝ) (C : ℝ) :=
  ∀ i w, bill a w ≤ F (P.print (i::w)) ∧ F (P.print (i::w)) ≤ bill a (i::w) + C

variable {F : List A → ℝ} {a : I → ℝ} {C : ℝ}

lemma realized (h : P.charged F a C) (x : Path I) (k : ℕ) (hk : 0 < k) :
    bill a (chunk k x) - a (x 0) ≤ F (P.raw (P.time x k) x) ∧
    F (P.raw (P.time x k) x) ≤ bill a (chunk k x) + C := by
  rw [P.restore]
  obtain _|k := k
  · omega
  rw [full,Nat.add_comm,chunk_add,chunk_one,List.singleton_append,bill_cons,
    add_sub_cancel_left]
  exact h (x 0) (chunk k (shift 1 x))

lemma increasing (g : ∀ u v, F u ≤ F (u ++ v)) (x : Path I) :
    Monotone (fun n => F (P.raw n x)) := by
  intro n m h
  change F (P.raw n x) ≤ F (P.raw m x)
  rw [← P.agree x h]
  exact (g _ ((P.raw m x).drop n)).trans_eq (congrArg F (List.take_append_drop _ _))

variable [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Measure I} [IsProbabilityMeasure q] {p : Measure A} [IsProbabilityMeasure p]
    {c : ℝ}

omit [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem time_rate (it : Integrable P.count q) (e : (∫ i, P.count i ∂q) = c) :
    ∀ᵐ x ∂independent q, Tendsto (fun k : ℕ => (P.time x k : ℝ) / k) atTop (𝓝 c) := by
  simp_rw [P.read_time,← e]
  exact bill_average (fun i => Nat.cast_nonneg _) it

/-- The finite-mean and infinite-mean cases use the same deterministic
comparison. Cancellation is not required. -/
theorem cost_rate (h : ∀ n, MeasurePreserving ((List.take n) ∘ P.print) (draw q n) (draw p n))
    (it : Integrable P.count q) (e : (∫ i, P.count i ∂q) = c) (pos : 0 < c)
    (g : ∀ u v, F u ≤ F (u ++ v)) (nn : ∀ i, 0 ≤ a i) (pay : P.charged F a C) :
    (Integrable a q → ∀ᵐ x ∂independent p, Tendsto (fun n : ℕ => F (chunk n x) / n)
        atTop (𝓝 ((∫ i, a i ∂q) / c))) ∧
    (¬ Integrable a q → ∀ᵐ x ∂independent p, Tendsto (fun n : ℕ => F (chunk n x) / n)
        atTop atTop) := by
  have r := P.time_rate it e
  constructor
  · intro loss
    apply P.transfer h
    filter_upwards [r,bill_average nn loss] with x clock m
    apply BetweenReturns.recover (P.zero x) (P.elapsed x) pos clock (P.increasing g x)
    have lo := m.sub (tendsto_const_div_atTop_nhds_zero_nat (a (x 0)))
    have hi := m.add (tendsto_const_div_atTop_nhds_zero_nat C)
    rw [sub_zero] at lo
    rw [add_zero] at hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · filter_upwards [eventually_gt_atTop 0] with k hk
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (P.realized pay x k hk).1 (Nat.cast_nonneg _)
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [← add_div]
    exact div_le_div_of_nonneg_right (P.realized pay x k hk).2 (Nat.cast_nonneg _)
  intro loss
  apply P.transfer h
  filter_upwards [r,bill_infinite nn loss] with x clock m
  apply BetweenReturns.recover_infinite (P.zero x) (P.elapsed x) pos clock (P.increasing g x)
  apply Filter.tendsto_atTop.2
  intro M
  filter_upwards [eventually_gt_atTop 0,m.eventually (eventually_ge_atTop (M+1)),
    (tendsto_const_div_atTop_nhds_zero_nat (a (x 0))).eventually
      (gt_mem_nhds zero_lt_one)] with k hk high low
  have l := div_le_div_of_nonneg_right (P.realized pay x k hk).1 (Nat.cast_nonneg (α := ℝ) k)
  rw [sub_div] at l
  linarith only [high,low,l]

end Printed

end CutOverlaps.History.Junction.ReturnPlane
end

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal

namespace CutOverlaps.History.Junction.ReturnPlane

namespace Other

variable {A : Type*} (v : List A)

theorem raw_size (w : List (Option (Other v))) :
    (w.flatMap (read v)).length = w.length * v.length := by
  induction w with
  | nil => simp
  | cons i w ih => simp only [List.flatMap_cons,List.length_append,size,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm v.length]

def runs (len : 0 < v.length) : Printed (List (Other v)) A where
  print w := (emit w).flatMap (read v)
  nil := rfl
  cat a b := by simp only [emit_append,List.flatMap_append]
  long w := by
    rw [raw_size]
    exact (emit_length w).trans (Nat.le_mul_of_pos_right _ len)

lemma same_take (n : ℕ) (len : 0 < v.length) (w : List (Option (Other v))) :
    (w.flatMap (read v)).take n = ((w.take n).flatMap (read v)).take n := by
  rcases le_total n w.length with h|h
  · have a : n ≤ ((w.take n).flatMap (read v)).length := by
      rw [raw_size,List.length_take,min_eq_left h]
      exact Nat.le_mul_of_pos_right n len
    conv_lhs => rw [← List.take_append_drop n w,List.flatMap_append,
      List.take_append_of_le_length a]
  rw [List.take_of_length_le h]

variable [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Measure A) [IsProbabilityMeasure p] (pos : ∀ i, p {i} ≠ 0)

theorem printed_law (len : 0 < v.length) (n : ℕ) :
    MeasurePreserving ((List.take n) ∘ (runs v len).print)
      (draw (model v p pos).law n) (draw p n) := by
  let d := model v p pos
  have a := (blocked_draw p (block v p pos) n).comp (d.raw_preserving n n le_rfl)
  have b := (draw_take p n _ (Nat.le_mul_of_pos_right n len)).comp a
  convert b using 1
  funext w
  exact same_take v n len (emit w)

theorem printed_mean (len : 0 < v.length) :
    Integrable (runs v len).count (model v p pos).law ∧
      (∫ i, (runs v len).count i ∂(model v p pos).law) =
      (v.length:ℝ) / (model v p pos).chance := by
  let d := model v p pos
  let dur := fun i : List (Other v) => i.length + 1
  have eq : d.t * (∫⁻ i, (dur i:ℝ≥0∞) ∂d.law) = 1 := by
    simpa only [dur,Nat.cast_add,Nat.cast_one] using d.duration
  have fin : (∫⁻ i, (dur i:ℝ≥0∞) ∂d.law) ≠ ∞ := by
    intro inf
    rw [inf,ENNReal.mul_top d.mark.ne'] at eq
    exact ENNReal.one_ne_top eq.symm
  obtain ⟨i,m⟩ := size_integral d.law dur fin
  have a : (runs v len).count = fun w => (dur w:ℝ) * v.length := by
    funext w
    change (((emit [w]).flatMap (read v)).length:ℝ) = _
    rw [raw_size,Nat.cast_mul]
    simp [emit,dur]
  rw [a]
  refine ⟨i.mul_const _,?_⟩
  rw [integral_mul_const,m]
  have z : d.chance * (∫⁻ i, (dur i:ℝ≥0∞) ∂d.law).toReal = 1 := by
    rw [Blocks.chance,← ENNReal.toReal_mul,eq,ENNReal.toReal_one]
  apply (eq_div_iff d.chance_pos.ne').mpr
  rw [mul_comm _ (d.chance),←mul_assoc,z,one_mul]

end Other

end CutOverlaps.History.Junction.ReturnPlane
end
