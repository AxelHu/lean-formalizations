import RenewalKernel
import IndependentLetters

/-! ### RenewalSteps -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address

/-- Countable iid steps with a strictly positive lower bound on the lengths.
The weights are those of the probability measure, not extra input data. -/
structure Steps (ι : Type*) [MeasurableSpace ι] where
  law : Measure ι
  prob : IsProbabilityMeasure law
  ell : ι → ℝ
  lo : ℝ
  pos : 0 < lo
  lower : ∀ i, lo ≤ ell i

attribute [instance] Steps.prob

namespace Steps

variable {ι : Type*} [MeasurableSpace ι] (S : Steps ι)

def epoch (n : ℕ) (w : ℕ → ι) := ∑ j ∈ Finset.range n, S.ell (w j)

lemma first (n : ℕ) (i : ι) (w : ℕ → ι) :
    S.epoch (n+1) (prepend i w) = S.ell i + S.epoch n w := by
  rw [epoch,Finset.sum_range_succ', add_comm]
  rfl

lemma minimum (n : ℕ) (w : ℕ → ι) : (n:ℝ)*S.lo ≤ S.epoch n w := by
  simpa using Finset.sum_le_sum (s := Finset.range n) (fun j _ ↦ S.lower (w j))

def cdf (t : ℝ) (n : ℕ) := (iid S.law).real {w | S.epoch n w ≤ t}

lemma start (t : ℝ) : S.cdf t 0 = if 0 ≤ t then 1 else 0 := by
  by_cases h : 0 ≤ t <;> simp [cdf,epoch,h]

lemma monotone {t u : ℝ} (h : t ≤ u) (n : ℕ) : S.cdf t n ≤ S.cdf u n := by
  exact measureReal_mono (fun _ hw ↦ le_trans hw h)

lemma vanishes {t : ℝ} {n : ℕ} (h : t < (n:ℝ)*S.lo) : S.cdf t n = 0 := by
  have z : {w | S.epoch n w ≤ t} = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦
      h.not_ge ((S.minimum n w).trans hw)
  simp [cdf,z]

def G (t : ℝ) := ∑' n, S.cdf t n

lemma enough (t : ℝ) : ∃ N : ℕ, t < (N:ℝ)*S.lo := by
  obtain ⟨N,h⟩ := exists_nat_gt (t/S.lo)
  exact ⟨N,(div_lt_iff₀ S.pos).mp h⟩

lemma truncate {t : ℝ} {N : ℕ} (h : t < (N:ℝ)*S.lo) :
    S.G t = ∑ n ∈ Finset.range N, S.cdf t n := by
  apply tsum_eq_sum
  intro n hn
  have le : (N:ℝ) ≤ n := by exact_mod_cast (not_lt.mp (fun a ↦ hn (Finset.mem_range.mpr a)))
  exact S.vanishes (h.trans_le (mul_le_mul_of_nonneg_right le S.pos.le))

lemma ordered : Monotone S.G := by
  intro t u h
  obtain ⟨N,hN⟩ := S.enough u
  rw [S.truncate hN,S.truncate (h.trans_lt hN)]
  exact Finset.sum_le_sum fun n _ ↦ S.monotone h n

end Steps

end RenewalWindow
end

/-! ### RenewalLaw -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address

lemma disjoint_sum {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : ι → Set Ω}
    (d : Pairwise (fun i j ↦ Disjoint (f i) (f j))) (h : ∀ i, MeasurableSet (f i)) :
    HasSum (fun i ↦ μ.real (f i)) (μ.real (⋃ i, f i)) := by
  have e := measure_iUnion (μ := μ) d h
  have l : ∑' i, μ (f i) ≠ ∞ := by rw [← e]; exact measure_ne_top _ _
  simp only [measureReal_def, e, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top μ _)]
  exact ENNReal.hasSum_toReal l

/-- First-letter disintegration, used both for the renewal equation
and for extending cylinder estimates to measurable observations. -/
lemma split_first {ι : Type*} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (p : Measure ι) [IsProbabilityMeasure p]
    {E : Set (ℕ → ι)} (hm : MeasurableSet E) :
    HasSum (fun i ↦ p.real {i} * (iid p).real (prepend i ⁻¹' E)) ((iid p).real E) := by
  let f := fun i ↦ ({i} : Set ι) ×ˢ (prepend i ⁻¹' E)
  have md (i : ι) : MeasurableSet (f i) := (measurableSet_singleton _).prod
    ((measurable_prepend.comp (measurable_const.prodMk measurable_id)) hm)
  have hd : Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun z hz hu ↦ hij ?_
    exact (Set.mem_singleton_iff.mp hz.1).symm.trans (Set.mem_singleton_iff.mp hu.1)
  have h := disjoint_sum (p.prod (iid p)) hd md
  have e : (fun z : ι × (ℕ → ι) ↦ prepend z.1 z.2) ⁻¹' E = ⋃ i, f i := by
    ext ⟨i,w⟩
    simp [f]
  have eq : (iid p).real E = (p.prod (iid p)).real (⋃ i, f i) := by
    rw [measureReal_def]
    nth_rw 1 [← iid_prepend p]
    rw [Measure.map_apply measurable_prepend hm, e]
    rfl
  rw [eq]
  apply h.congr_fun
  intro i
  exact (measureReal_prod_prod _ _).symm

namespace Steps
variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (S : Steps ι)

lemma weights : HasSum (fun i ↦ S.law.real {i}) 1 := by
  have d : Pairwise (fun i j : ι ↦ Disjoint ({i} : Set ι) {j}) := by
    intro i j h; simpa using h
  have cover : (⋃ i : ι, ({i} : Set ι)) = univ := by ext; simp
  simpa only [cover,probReal_univ] using disjoint_sum S.law (f := fun i ↦ {i}) d measurableSet_singleton

lemma epoch_meas (n : ℕ) : Measurable (S.epoch n) := by
  have m : Measurable S.ell := measurable_of_countable _
  unfold epoch
  fun_prop

lemma convolution (t : ℝ) (n : ℕ) :
    HasSum (fun i ↦ S.law.real {i} * S.cdf (t - S.ell i) n) (S.cdf t (n+1)) := by
  have h := split_first S.law (measurableSet_le (S.epoch_meas (n+1)) (measurable_const (a := t)))
  apply h.congr_fun
  intro i
  have e : prepend i ⁻¹' {w | S.epoch (n+1) w ≤ t} = {w | S.epoch n w ≤ t - S.ell i} := by
    ext w
    simp [S.first,le_sub_iff_add_le']
  rw [e]
  rfl

end Steps

end RenewalWindow
end

/-! ### RenewalCalculation -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address

namespace Steps
variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (S : Steps ι)

lemma restart (t : ℝ) :
    HasSum (fun i ↦ S.law.real {i} * S.G (t - S.ell i))
           (S.G t - (if 0 ≤ t then 1 else 0)) := by
  obtain ⟨N,hN⟩ := S.enough t
  have h : HasSum (fun i ↦ ∑ n ∈ Finset.range N, S.law.real {i} * S.cdf (t - S.ell i) n)
      (∑ n ∈ Finset.range N, S.cdf t (n+1)) :=
    hasSum_sum (s := Finset.range N) (fun n _ ↦ S.convolution t n)
  have l : t < ((N+1:ℕ):ℝ) * S.lo := by
    push_cast
    rw [add_mul,one_mul]
    exact hN.trans (lt_add_of_pos_right _ S.pos)
  rw [S.truncate l, Finset.sum_range_succ', S.start, add_sub_cancel_right]
  apply h.congr_fun
  intro i
  rw [S.truncate ((sub_le_self _ (S.pos.le.trans (S.lower i))).trans_lt hN), Finset.mul_sum]

def equation : Equation ι where
  p i := S.law.real {i}
  positive i := measureReal_nonneg
  total := S.weights
  loss := S.ell
  step i := S.pos.trans_le (S.lower i)
  G := S.G
  increasing := S.ordered
  balance t := by
    have h := (S.weights.mul_right (S.G t)).sub (S.restart t)
    rw [one_mul,sub_sub_cancel] at h
    exact h.congr_fun fun i ↦ mul_sub _ _ _

lemma supported : ∃ i, 0 < S.law.real {i} := by
  by_contra! h
  have z (i : ι) : S.law.real {i} = 0 := le_antisymm (h i) measureReal_nonneg
  have e := S.weights.tsum_eq
  simp only [z,tsum_zero,zero_ne_one] at e

theorem half_open (hm : ¬ Summable (fun i ↦ S.law.real {i} * S.ell i))
    {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun t ↦ S.G t - S.G (t-b)) atTop (𝓝 0) := by
  obtain ⟨i,hi⟩ := S.supported
  exact S.equation.window i hi hm hb

end Steps

end RenewalWindow
end

/-! ### RenewalClosed -/

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal BigOperators Classical

namespace RenewalWindow

open MeasureTheory FlagRecovery.Barrier.Address

namespace Steps
variable {ι : Type*} [MeasurableSpace ι] (S : Steps ι)

/-- The closed endpoints allow both lattice and nonlattice increments. -/
def visit (t b : ℝ) (n : ℕ) := {w | S.epoch n w ∈ Icc t (t+b)}

def countMean (t b : ℝ) := ∑' n, (iid S.law).real (S.visit t b n)

lemma empty_at {t b : ℝ} {n : ℕ} (h : t+b < (n:ℝ)*S.lo) : S.visit t b n = ∅ := by
  exact Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦
    h.not_ge ((S.minimum n w).trans hw.2)

lemma stop {t b : ℝ} {N : ℕ} (h : t+b < (N:ℝ)*S.lo) :
    S.countMean t b = ∑ n ∈ Finset.range N, (iid S.law).real (S.visit t b n) := by
  apply tsum_eq_sum
  intro n hn
  have le : (N:ℝ) ≤ n := by exact_mod_cast (not_lt.mp (fun a ↦ hn (Finset.mem_range.mpr a)))
  rw [S.empty_at (h.trans_le (mul_le_mul_of_nonneg_right le S.pos.le)), measureReal_empty]

lemma hit_le (t b : ℝ) :
    (iid S.law).real {w | ∃ n, S.epoch n w ∈ Icc t (t+b)} ≤ S.countMean t b := by
  obtain ⟨N,hN⟩ := S.enough (t+b)
  rw [S.stop hN]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_biUnion_finset_le (Finset.range N)
    (S.visit t b))
  rintro w ⟨n,hn⟩
  have k : n < N := by
    by_contra! l
    have le : (N:ℝ) ≤ n := by exact_mod_cast l
    exact hN.not_ge (((mul_le_mul_of_nonneg_right le S.pos.le).trans
      (S.minimum n w)).trans hn.2)
  exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨Finset.mem_range.mpr k,hn⟩⟩

variable [Countable ι] [MeasurableSingletonClass ι]

lemma enlarge (t : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    S.countMean t b ≤ S.G (t+b) - S.G (t-1) := by
  obtain ⟨N,hN⟩ := S.enough (t+b)
  have l : t-1 ≤ t+b := by linarith
  rw [S.stop hN,S.truncate hN,S.truncate (l.trans_lt hN),← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have h : {w | S.epoch n w ≤ t-1} ⊆ {w | S.epoch n w ≤ t+b} :=
    fun _ a ↦ le_trans a l
  have m : MeasurableSet {w | S.epoch n w ≤ t-1} :=
    measurableSet_le (S.epoch_meas n) measurable_const
  rw [cdf,cdf,← measureReal_diff h m]
  refine measureReal_mono fun w hw ↦ ⟨hw.2,?_⟩
  exact not_le.mpr ((sub_lt_self t zero_lt_one).trans_le hw.1)

/-- Independent increments on the actual product law. No hypothesis on
the closed subgroup generated by the step lengths is needed. -/
theorem closed_window (hm : ¬ Summable (fun i ↦ S.law.real {i} * S.ell i))
    {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun t ↦ ∑' n, (iid S.law).real {w | S.epoch n w ∈ Icc t (t+b)})
        atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (iid S.law).real {w | ∃ n, S.epoch n w ∈ Icc t (t+b)})
        atTop (𝓝 0) := by
  have h : Tendsto (fun t ↦ t+b) atTop atTop := by
    refine tendsto_atTop.mpr fun u ↦ ?_
    filter_upwards [eventually_ge_atTop (u-b)] with x hx
    exact sub_le_iff_le_add.mp hx
  have e := (S.half_open hm (show 0 ≤ b+1 by linarith)).comp h
  have a : Tendsto (fun t ↦ S.countMean t b) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
      (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ measureReal_nonneg) ?_
    refine Eventually.of_forall fun t ↦ ?_
    change S.countMean t b ≤ S.G (t+b) - S.G (t+b-(b+1))
    rw [show t+b-(b+1)=t-1 by ring]
    exact S.enlarge t hb
  exact ⟨a,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun t ↦ S.hit_le t b)⟩

end Steps

end RenewalWindow
end
