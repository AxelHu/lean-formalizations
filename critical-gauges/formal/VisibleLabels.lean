import IndependentCoding
import GaugedCovers
import RealDimension
import FirstHits
import BarrierEstimates
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import ExteriorCosts

/-! ### MarkedSets -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric Address
open scoped ENNReal

variable {I J E : Type*} {v : I → J}

def fiberAt (S : Set ((ℕ → J) × E)) (ω : ℕ → J) := (fun x => (ω,x)) ⁻¹' S

/-- A single measurable set with a uniform budget on all fibers. -/
def Screen [MeasurableSpace J] [MeasurableSpace E] [MetricSpace E] (g : ℝ≥0∞ → ℝ≥0∞) (S : Set ((ℕ → J) × E)) (M : ℝ) :=
  MeasurableSet S ∧ ∀ ω, IsCompact (fiberAt S ω) ∧ Priced g (fiberAt S ω) M

def suffixMap (ω : ℕ → J) := fun n => ω (n+1)

def graft (v : I → J) (Y : I → Set ((ℕ → J) × E)) :=
  ⋃ i, {z : (ℕ → J) × E | z.1 0 = v i ∧ (suffixMap z.1,z.2) ∈ Y i}

theorem graft_mem {Y : I → Set ((ℕ → J) × E)} {ω : ℕ → J} {x : E} {i : I}
    (hx : (ω,x) ∈ Y i) : (prepend (v i) ω,x) ∈ graft v Y :=
  Set.mem_iUnion.mpr ⟨i,rfl,hx⟩

theorem graft_measurable [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace E] {Y : I → Set ((ℕ → J) × E)}
    [Countable I] (h : ∀ i, MeasurableSet (Y i)) : MeasurableSet (graft v Y) := by
  have t : Measurable (suffixMap (J := J)) := measurable_pi_iff.mpr
    (fun n => measurable_pi_apply (n+1))
  refine MeasurableSet.iUnion (fun i => ?_)
  exact (((measurable_pi_apply 0).comp measurable_fst) (measurableSet_singleton _)).inter
    ((t.comp measurable_fst |>.prodMk measurable_snd) (h i))

open scoped Classical in
theorem graft_fiber (v : I → J) (Y : I → Set ((ℕ → J) × E)) (ω : ℕ → J) :
    fiberAt (graft v Y) ω =
      ⋃ i, if v i = ω 0 then fiberAt (Y i) (suffixMap ω) else ∅ := by
  ext x
  simp only [fiberAt,graft,Set.mem_preimage,Set.mem_iUnion,Set.mem_setOf_eq]
  apply exists_congr
  intro i
  by_cases e : v i = ω 0
  · simp [e]
  simp [e,Ne.symm e]

end Passage
end FlagRecovery.Barrier
end

/-! ### VisibleBudget -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric Address
open scoped ENNReal

variable {I J E : Type*} [Fintype I] {p : Law I} {v : I → J}
    [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace E]
    [MetricSpace E] {g : ℝ≥0∞ → ℝ≥0∞} {M : ℝ}

/-- A visible mark spends at most one conditional probability row. -/
theorem Screen.combine {Y : I → Set ((ℕ → J) × E)} (pm : 0 ≤ M)
    (part : ∀ i, Screen g (Y i) (conditionalWeight p v i * M)) :
    Screen g (graft v Y) M := by
  classical
  refine ⟨graft_measurable (fun i => (part i).1),fun ω => ?_⟩
  rw [graft_fiber]
  let X := fun i => if v i = ω 0 then fiberAt (Y i) (suffixMap ω) else ∅
  let c := fun i => if v i = ω 0 then conditionalWeight p v i else 0
  have one (i) : IsCompact (X i) ∧ Priced g (X i) (c i * M) := by
    unfold X c
    split
    · exact (part i).2 _
    exact ⟨isCompact_empty,Priced.empty _ _⟩
  have nn (i) : 0 ≤ c i := by
    unfold c
    split
    · exact (conditional_pos _ _ _).le
    exact le_rfl
  refine ⟨isCompact_iUnion (fun i => (one i).1),
    (Priced.all X (fun i => c i * M) (fun i => mul_nonneg (nn i) pm)
      (fun i => (one i).2)).mono ?_⟩
  rw [← sum_mul]
  exact mul_le_of_le_one_left pm (conditional_sum p v (ω 0))

omit [MeasurableSingletonClass J] in
theorem Screen.empty (g : ℝ≥0∞ → ℝ≥0∞) (M : ℝ) :
    Screen g (∅ : Set ((ℕ → J) × E)) M :=
  ⟨MeasurableSet.empty,fun _ => ⟨isCompact_empty,Priced.empty _ _⟩⟩

omit [MeasurableSingletonClass J] in
theorem Screen.full_mark [BorelSpace E] {X : Set E} (h : IsCompact X)
    (paid : Priced g X M) : Screen g (Prod.snd ⁻¹' X : Set ((ℕ → J) × E)) M :=
  ⟨measurable_snd h.measurableSet,fun _ => ⟨h,paid⟩⟩

end Passage
end FlagRecovery.Barrier
end

/-! ### VisiblePrice -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric
open scoped ENNReal

variable {I J E : Type*} [Fintype I] {p : Law I} {v : I → J}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : I → E →L[ℝ] E} {b : I → E} {r : ℕ} {t : ℝ}

variable [Nontrivial E] {D d K c R : ℝ}

theorem observed_price [Nontrivial (Form E r)] [Nontrivial (Form E (r+1))]
    (p : Law I) (v : I → J) (onto : ∀ i, Function.Surjective (A i))
    (pay : Pays t D d c K) (w : List I) (y : E)
    (gap : Real.log ‖pull r (cylinder A w)‖ -
      Real.log ‖pull (r+1) (cylinder A w)‖ ≤ D*w.length)
    {X : Set E} (comp : IsCompact X) (ne : X.Nonempty) (pr : 0 < R)
    (rad : ∀ x ∈ X, ‖x‖ ≤ R)
    {m : ℝ} (pm : 0 < m) (hit : barrier (observedCost p v A r t) d
      (overhead r R + K - Real.log m) w ≤ 0) :
    Priced (gauge (r+t) c) ((fun x => cylinder A w x + y) '' X)
      (conditionalWord p v w * m) := by
  apply (priced_image (cylinder A w) y (Nat.cast_nonneg w.length) pay
    (pull_norm_pos p onto w) (pull_norm_pos p onto w) gap comp ne pr rad).mono
  apply (Real.le_log_iff_exp_le (mul_pos (word_positive p v w) pm)).mp
  rw [Real.log_mul (word_positive p v w).ne' pm.ne']
  have eq := observed_ratio p v onto (r := r) t w
  rw [exteriorCost,Real.log_exp] at eq
  unfold barrier at hit
  linarith

end Passage
end FlagRecovery.Barrier
end

/-! ### AllFibers -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric Filter Topology
open scoped ENNReal

variable {J E : Type*} [MeasurableSpace J] [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure ((ℕ → J) × E)} [IsProbabilityMeasure μ] {s c : ℝ}

def UniformContent (μ : Measure ((ℕ → J) × E)) (s c : ℝ) :=
  ∀ ε m : ℝ, 0 < ε → 0 < m → ∃ S, Screen (gauge s c) S m ∧ μ.real Sᶜ ≤ ε

def CommonNullSet (μ : Measure ((ℕ → J) × E)) (s c : ℝ) :=
  ∃ S : ℕ → Set ((ℕ → J) × E), (∀ n, MeasurableSet (S n)) ∧ μ (⋃ n, S n)ᶜ = 0 ∧
    ∀ ω n, IsCompact (fiberAt (S n) ω) ∧ Measure.mkMetric (gauge s c) (fiberAt (S n) ω) = 0

theorem UniformContent.compact (h : UniformContent μ s c)
    (hs : 0 < s) (hc : 0 ≤ c) {ε : ℝ} (he : 0 < ε) :
    ∃ S, MeasurableSet S ∧ μ Sᶜ ≤ ENNReal.ofReal ε ∧
      ∀ ω, IsCompact (fiberAt S ω) ∧ Measure.mkMetric (gauge s c) (fiberAt S ω) = 0 := by
  let a (n : ℕ) : ℝ := (1/2:ℝ)^n
  let e (n : ℕ) := (ε/2)*a n
  have pos (n) : 0 < a n := by unfold a; positivity
  have lim : Tendsto a atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  have ep (n) : 0 < e n := mul_pos (half_pos he) (pos _)
  choose X cov small using fun n => h (e n) (min (a n) (a n ^ s)) (ep n)
    (lt_min (pos _) (Real.rpow_pos_of_pos (pos n) _))
  refine ⟨⋂ n, X n,MeasurableSet.iInter (fun n => (cov n).1),?_,?_⟩
  · have sum : Summable e :=
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
    have eq : ∑' n, e n = ε := by
      unfold e a
      rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    rw [Set.compl_iInter]
    apply (measure_iUnion_le _).trans
    calc
      _ ≤ ∑' n, ENNReal.ofReal (e n) := by
        apply ENNReal.tsum_le_tsum
        intro n
        exact (ENNReal.ofReal_toReal (measure_ne_top μ (X n)ᶜ)).symm.le.trans
          (ENNReal.ofReal_le_ofReal (small n))
      _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (ep n).le) sum,eq]
  intro ω
  have eq : fiberAt (⋂ n, X n) ω = ⋂ n, fiberAt (X n) ω := Set.preimage_iInter
  rw [eq]
  have q (n) := (cov n).2 ω
  exact ⟨(q 0).1.of_isClosed_subset (isClosed_iInter (fun n => (q n).1.isClosed))
      (Set.iInter_subset _ 0),
    gauge_null hs hc pos lim (fun n => ⟨_,Set.iInter_subset _ n,(q n).2⟩)⟩

theorem UniformContent.common (h : UniformContent μ s c)
    (hs : 0 < s) (hc : 0 ≤ c) : CommonNullSet μ s c := by
  let a (n : ℕ) : ℝ := (1/2:ℝ)^n
  have lim : Tendsto a atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  choose S meas low null using fun n => h.compact hs hc
    (show 0 < a n by unfold a; positivity)
  refine ⟨S,meas,le_antisymm ?_ bot_le,fun ω n => null n ω⟩
  have lim' := ENNReal.tendsto_ofReal lim
  rw [ENNReal.ofReal_zero] at lim'
  exact ge_of_tendsto lim' (Eventually.of_forall fun n =>
    (measure_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion S n))).trans (low n))

end Passage
end FlagRecovery.Barrier
end

/-! ### JointStationarity -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric Address
open scoped ENNReal

variable {I J E : Type*} [Fintype I] {p : Law I} {v : I → J}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : I → E →L[ℝ] E} {b : I → E} {r : ℕ} {t : ℝ}

variable [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace E] [BorelSpace E] {g : ℝ≥0∞ → ℝ≥0∞}

variable {μ : Measure ((ℕ → J) × E)} [IsProbabilityMeasure μ]
    {ε M : ℝ} {B : E →L[ℝ] E} {y : E}

def letterPair (v : I → J) (A : I → E →L[ℝ] E) (b : I → E)
    (i : I) (z : (ℕ → J) × E) := (prepend (v i) z.1,A i z.2 + b i)

def fixedPrefix (B : E →L[ℝ] E) (y : E) (z : (ℕ → J) × E) :=
  (z.1,B z.2 + y)

/-- The present space carries the observed sequence together with the point.
    No field of conditional probabilities has to be selected. -/
def JointStationary (μ : Measure ((ℕ → J) × E)) (p : Law I) (v : I → J)
    (A : I → E →L[ℝ] E) (b : I → E) :=
  ∀ S : Set ((ℕ → J) × E), MeasurableSet S →
    μ.real S = ∑ i, p.p i * μ.real (letterPair v A b i ⁻¹' S)

def Resolved (μ : Measure ((ℕ → J) × E)) (g : ℝ≥0∞ → ℝ≥0∞)
    (B : E →L[ℝ] E) (y : E) (M ε : ℝ) :=
  ∃ S, Screen g S M ∧ μ.real (fixedPrefix B y ⁻¹' Sᶜ) ≤ ε

theorem JointStationary.combine (stat : JointStationary μ p v A b)
    (hm : 0 ≤ M) {e : I → ℝ}
    (part : ∀ i, Resolved μ g (B*A i) (B (b i)+y)
      (conditionalWeight p v i * M) (ε + e i)) :
    Resolved μ g B y M (ε + ∑ i, p.p i * e i) := by
  choose Y good mass using part
  have up := Screen.combine hm good
  refine ⟨graft v Y,up,?_⟩
  have meas : Measurable (fixedPrefix (J := J) B y) :=
    measurable_fst.prodMk ((B.continuous.add (continuous_const (y := y))).measurable.comp measurable_snd)
  rw [stat _ (meas up.1.compl)]
  calc
    _ ≤ ∑ i, p.p i * (ε+e i) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (p.pos i).le
      refine le_trans (measureReal_mono ?_) (mass i)
      intro z hz
      change (prepend (v i) z.1,B (A i z.2 + b i)+y) ∉ graft v Y at hz
      change (z.1,(B*A i) z.2 + (B (b i)+y)) ∉ Y i
      rw [map_add,add_assoc] at hz
      exact fun bad => hz (graft_mem bad)
    _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul,p.total,one_mul]

end Passage
end FlagRecovery.Barrier
end

/-! ### ObservedStopping -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric Address
open scoped ENNReal

variable {I J E : Type*} [Fintype I] {p : Law I} {v : I → J}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : I → E →L[ℝ] E} {b : I → E} {r : ℕ} {t : ℝ}

variable [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace E] [BorelSpace E] {g : ℝ≥0∞ → ℝ≥0∞}

variable {μ : Measure ((ℕ → J) × E)} [IsProbabilityMeasure μ]
    {ε M : ℝ} {B : E →L[ℝ] E} {y : E}

omit [MeasurableSingletonClass J] in
/-- Pay the outer ball on all marks as soon as the current word succeeds. -/
theorem resolved_now {K : Set E} (comp : IsCompact K) (tail : μ.real (Prod.snd ⁻¹' Kᶜ) ≤ ε)
    (priced : Priced g ((fun x => B x+y) '' K) M) :
    Resolved μ g B y M ε := by
  have ok := comp.image (B.continuous.add (continuous_const (y := y)))
  refine ⟨_,Screen.full_mark ok priced,le_trans (measureReal_mono ?_) tail⟩
  intro z hz h
  exact hz (Set.mem_image_of_mem (fun x => B x+y) h)

theorem JointStationary.stop (stat : JointStationary μ p v A b)
    {H : List I → ℝ} {K : Set E}
    (comp : IsCompact K) (tail : μ.real (Prod.snd ⁻¹' Kᶜ) ≤ ε) (pm : 0 < M)
    (paid : ∀ w, H w ≤ 0 → ∀ y, Priced g
      ((fun x => cylinder A w x + y) '' K) (conditionalWord p v w*M))
    (n : ℕ) (w : List I) (y : E) :
    Resolved μ g (cylinder A w) y (conditionalWord p v w*M)
      (ε + (history p).live H n w) := by
  induction n generalizing w y with
  | zero =>
    simp only [Chain.live]
    split
    · exact ⟨∅,Screen.empty _ _,measureReal_le_one.trans
        (le_add_of_nonneg_left (measureReal_nonneg.trans tail))⟩
    next miss =>
      rw [add_zero]
      exact resolved_now comp tail (paid w (le_of_not_gt miss) y)
  | succ n ih =>
    simp only [Chain.live]
    split
    next go =>
      apply stat.combine (mul_pos (word_positive _ _ _) pm).le
        (e := fun i => (history p).live H n (w++[i]))
      intro i
      rw [← mul_assoc,mul_comm (conditionalWeight p v i),← conditional_snoc,
        ← cylinder_snoc]
      exact ih _ _
    next miss =>
      rw [add_zero]
      exact resolved_now comp tail (paid w (le_of_not_gt miss) y)

end Passage
end FlagRecovery.Barrier
end

/-! ### JointBound -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric Address
open scoped ENNReal

variable {I J E : Type*} [Fintype I] {p : Law I} {v : I → J}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : I → E →L[ℝ] E} {b : I → E} {r : ℕ} {t : ℝ}

variable [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace E] [BorelSpace E] {g : ℝ≥0∞ → ℝ≥0∞}

variable {μ : Measure ((ℕ → J) × E)} [IsProbabilityMeasure μ]
    {ε M : ℝ} {B : E →L[ℝ] E} {y : E}

variable [FiniteDimensional ℝ E] {D d K c : ℝ}

theorem JointStationary.uniform [Nontrivial E] [Nontrivial (Form E r)]
    [Nontrivial (Form E (r+1))] (stat : JointStationary μ p v A b)
    (onto : ∀ i, Function.Surjective (A i))
    (gap : ∀ w, Real.log ‖pull r (cylinder A w)‖ -
      Real.log ‖pull (r+1) (cylinder A w)‖ ≤ D*w.length)
    (pay : Pays t D d c K)
    (exit : ∀ a ε : ℝ, 0 < ε → ∃ n,
      (history p).live (barrier (observedCost p v A r t) d a) n [] < ε) :
    UniformContent μ (r+t) c := by
  intro ε m he pm
  obtain ⟨Y,comp,tail⟩ := Row.tight (μ := μ.snd) _ (half_pos he)
  obtain ⟨l,hY⟩ := comp.isBounded.subset_closedBall 0
  let R := max l 1
  have pr : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  let L := closedBall (0:E) R
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have small : μ.real (Prod.snd ⁻¹' Lᶜ) ≤ ε/2 := by
    have q : μ.snd.real Lᶜ ≤ ε/2 :=
      (measureReal_mono (Set.compl_subset_compl.mpr
        (hY.trans (closedBall_subset_closedBall (le_max_left l 1))))).trans tail
    rwa [Measure.real,Measure.snd_apply (isClosed_closedBall.measurableSet.compl)] at q
  have rad (x) (hx : x ∈ L) : ‖x‖ ≤ R := by
    rwa [mem_closedBall,dist_zero_right] at hx
  have ne : L.Nonempty := ⟨0,mem_closedBall_self pr.le⟩
  obtain ⟨n,hn⟩ := exit (overhead r R+K-Real.log m) _ (half_pos he)
  obtain ⟨S,bill,miss⟩ := stat.stop
    (H := barrier (observedCost p v A r t) d (overhead r R+K-Real.log m))
    (g := gauge (r+t) c) (isCompact_closedBall _ _) small pm
    (fun w hit y => observed_price p v onto pay w y (gap w)
      (isCompact_closedBall _ _) ne pr rad pm hit) n [] 0
  refine ⟨S,by simpa [conditionalWord] using bill,?_⟩
  have bound := miss.trans (le_of_lt (add_lt_add_right hn (ε/2)))
  rw [add_halves] at bound
  have e : fixedPrefix (J := J) (cylinder A []) 0 = id := by
    funext z
    simp [cylinder,fixedPrefix]
  rwa [e,Set.preimage_id] at bound

end Passage
end FlagRecovery.Barrier
end

/-! ### ConditionalSlice -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric Filter Topology
open scoped ENNReal

variable {J E : Type*} [MeasurableSpace J] [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure ((ℕ → J) × E)} [IsProbabilityMeasure μ] {s c : ℝ}

variable [Nonempty E] [StandardBorelSpace E]

/-- Every fiber is null. Disintegration assigns full probability to that
    fiber for almost every mark sequence. -/
theorem CommonNullSet.conditional (h : CommonNullSet μ s c) :
    ∀ᵐ ω ∂μ.fst, ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧
      μ.condKernel ω (⋃ j, X j)ᶜ = 0 ∧ Measure.mkMetric (gauge s c) (⋃ j, X j) = 0 := by
  obtain ⟨S,_,full,null⟩ := h
  have a : ∀ᵐ z ∂μ, z ∈ ⋃ n, S n := ae_iff.mpr full
  rw [← μ.disintegrate μ.condKernel] at a
  filter_upwards [Measure.ae_ae_of_ae_compProd a] with ω hω
  refine ⟨fun n => fiberAt (S n) ω,fun n => (null ω n).1,?_,
    measure_iUnion_null (fun n => (null ω n).2)⟩
  have ok : ∀ᵐ x ∂μ.condKernel ω, x ∈ ⋃ n, fiberAt (S n) ω := by
    filter_upwards [hω] with x hx
    simpa only [Set.mem_iUnion,fiberAt,Set.mem_preimage] using hx
  exact ae_iff.mp ok

end Passage
end FlagRecovery.Barrier
end

/-! ### JointCarrier -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset


namespace Passage

open MeasureTheory Measure Metric Address
open scoped ENNReal

variable {I J E : Type*} [Fintype I] {p : Law I} {v : I → J}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : I → E →L[ℝ] E} {b : I → E} {r : ℕ} {t : ℝ}

variable [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace E] [BorelSpace E] {g : ℝ≥0∞ → ℝ≥0∞}

variable {μ : Measure ((ℕ → J) × E)} [IsProbabilityMeasure μ]
    {ε M : ℝ} {B : E →L[ℝ] E} {y : E}

variable [FiniteDimensional ℝ E]

/-- A single full joint set, with no exceptional mark sequence in
    the nullity assertion. The gauge is uniform over translations. -/
theorem ObservedSavings.common (hr : r+1 ≤ Module.finrank ℝ E)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (onto : ∀ i, Function.Surjective (A i))
    (h : ObservedSavings p v A r t) :
    ∃ c > 0, ∀ (b : I → E) (μ : Measure ((ℕ → J) × E)) [IsProbabilityMeasure μ],
      JointStationary μ p v A b → CommonNullSet μ (r+t) c := by
  haveI : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  haveI := form_nontrivial (E := E) (r := r) (by omega)
  haveI := form_nontrivial (E := E) hr
  obtain ⟨D,hD,gap⟩ := adjacent_gap (r := r) p onto
  obtain ⟨d,hd,hit⟩ := h.deep onto ⟨ht.1.le,ht.2⟩
  obtain ⟨c,pc,K,_,pay⟩ := balance ht hD hd
  exact ⟨c,pc,fun _ _ _ stat => (stat.uniform onto gap pay hit).common
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ht.1) pc.le⟩

theorem JointStationary.strict (stat : JointStationary μ p v A b)
    (hr : r+1 ≤ Module.finrank ℝ E) (ht : t ∈ Set.Ioc (0:ℝ) 1)
    (onto : ∀ i, Function.Surjective (A i)) (h : observedRate p v A r t < 0)
    (c : ℝ) (pc : 0 < c) :
    CommonNullSet μ (r+t) c := by
  haveI : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  haveI := form_nontrivial (E := E) (r := r) (by omega)
  haveI := form_nontrivial (E := E) hr
  obtain ⟨D,hD,gap⟩ := adjacent_gap (r := r) p onto
  have pd := zero_lt_one.trans_le hD
  obtain ⟨K,_,pay⟩ := fixed_balance ht hD pc
  have x := observed_control p v onto (r := r) (t := t) ⟨ht.1.le,ht.2⟩
  exact (stat.uniform onto gap pay (x.any_barrier h (by positivity))).common
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ht.1) pc.le

end Passage
end FlagRecovery.Barrier
end
