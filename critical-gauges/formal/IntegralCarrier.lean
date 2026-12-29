import PositiveWords
import FiniteGeometry
import OperatorGrowth
import EllipticCase
import IndependentCoding
import BarrierEstimates

/-! ### StoppedFamily -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open MeasureTheory

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def Stationary (μ : Measure E) (p : Law I) (A : I → E →L[ℝ] E) (b : I → E) :=
  ∀ S : Set E, MeasurableSet S →
    μ.real S = ∑ i, p.p i * μ.real ((fun x => A i x + b i) ⁻¹' S)

/-- A compact cover paid in ambient r-cost, tested on the original law. -/
def Reached (μ : Measure E) (r : ℕ) (D : E →L[ℝ] E) (c : E) (M e : ℝ) :=
  ∃ Y : Set E, IsCompact Y ∧ Cost r Y M ∧
    μ.real ((fun x => D x + c) ⁻¹' Yᶜ) ≤ e

variable {μ : Measure E} [IsProbabilityMeasure μ] {r : ℕ}
    {p : Law I} {A : I → E →L[ℝ] E} {b : I → E}
    {D : E →L[ℝ] E} {c : E} {M ε : ℝ}

omit [BorelSpace E] in
theorem give_up (μ : Measure E) [IsProbabilityMeasure μ]
    (he : 0 ≤ ε) (M : ℝ) (r : ℕ) (D : E →L[ℝ] E) (c : E) :
    Reached μ r D c M (ε+1) :=
  ⟨∅,isCompact_empty,Cost.empty _ _,measureReal_le_one.trans (le_add_of_nonneg_left he)⟩

theorem Reached.combine (stat : Stationary μ p A b) (hm : 0 ≤ M)
    {e : I → ℝ}
    (parts : ∀ i, Reached μ r (D*A i) (D (b i)+c) (p.p i*M) (ε+e i)) :
    Reached μ r D c M (ε + ∑ i, p.p i * e i) := by
  choose Y comp cost mass using parts
  let X := ⋃ i, Y i
  have K : IsCompact X := isCompact_iUnion comp
  have price := Cost.all Y (fun i => p.p i*M)
    (fun i => mul_nonneg (p.pos i).le hm) cost
  rw [← sum_mul,p.total,one_mul] at price
  refine ⟨X,K,price,?_⟩
  have meas : Measurable (fun x => D x + c) := (D.continuous.add (continuous_const (y := c))).measurable
  rw [stat _ (meas K.measurableSet.compl)]
  calc
    _ ≤ ∑ i, p.p i * (ε+e i) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (p.pos i).le
      refine le_trans (measureReal_mono ?_) (mass i)
      intro x hx
      change D (A i x + b i) + c ∉ X at hx
      rw [map_add,add_assoc] at hx
      exact fun bad => hx (Set.mem_iUnion.mpr ⟨i,bad⟩)
    _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul,p.total,one_mul]

end Passage
end FlagRecovery.Barrier
end

/-! ### StoppedContent -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open MeasureTheory

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {r : ℕ}
    {p : Law I} {A : I → E →L[ℝ] E} {b : I → E}
    {D : E →L[ℝ] E} {R l z ε : ℝ} {B : Form E r →L[ℝ] Form E r}
    {K : Set E}

/-- Total r-cost at the first crossing, before multiplication by the
    probability of the current prefix. -/
def tariff (r : ℕ) (l R : ℝ) := 2^r*(factor r*(l*R^r))

private theorem scale_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z l : ℝ} (hz : 0 < z) {B : V →L[ℝ] V} (hit : ‖B‖ ≤ l) :
    ‖z • B‖ ≤ z*l := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
  exact mul_le_mul_of_nonneg_left hit hz.le

omit [BorelSpace E] in
theorem pay_image (comp : IsCompact K) (ne : K.Nonempty) (rad : ∀ x ∈ K, ‖x‖ ≤ R)
    (tail : μ.real Kᶜ ≤ ε) (hr : 0 < R) (hl : 0 < l)
    (c : E) (hz : 0 < z) (he : pull r D = z • B) (hit : ‖B‖ ≤ l) :
    Reached μ r D c (z * tariff r l R) ε := by
  have vol : ‖pull r D‖*R^r ≤ z*l*R^r := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (scale_bound hz hit) (by positivity)
  have bill := image_cost D c comp ne rad hr.le (by positivity) vol
  refine ⟨(fun x => D x+c) '' K,comp.image (D.continuous.add (continuous_const (y := c))),?_,?_⟩
  · exact bill.mono (by unfold tariff; exact le_of_eq (by ring))
  refine le_trans (measureReal_mono ?_) tail
  intro x hx h
  exact hx (Set.mem_image_of_mem _ h)

/-- Cover only the words stopped by the given depth. Unstopped words
    contribute to the probability loss, never to the covering cost. -/
theorem stopped_cover (stat : Stationary μ p A b)
    (comp : IsCompact K) (ne : K.Nonempty) (rad : ∀ x ∈ K, ‖x‖ ≤ R)
    (tail : μ.real Kᶜ ≤ ε) (hr : 0 < R) (hl : 0 < l)
    (n : ℕ) (c : E) (hz : 0 < z) (he : pull r D = z • B) :
    Reached μ r D c (z * tariff r l R)
      (ε + (opChain p (weighted p A r)).live (fun G => ‖G‖ - l) n B) := by
  induction n generalizing D c B z with
  | zero =>
    simp only [Chain.live]
    split
    · exact give_up μ (measureReal_nonneg.trans tail) _ _ _ _
    next miss =>
      rw [add_zero]
      exact pay_image comp ne rad tail hr hl c hz he (le_of_not_gt (mt sub_pos.mpr miss))
  | succ n ih =>
    simp only [Chain.live]
    split
    next go =>
      have hM : 0 ≤ z * tariff r l R := by
        have f := factor_pos r
        unfold tariff
        positivity
      apply Reached.combine stat hM (e := fun i =>
        (opChain p (weighted p A r)).live (fun G => ‖G‖ - l) n (weighted p A r i * B))
      intro i
      rw [← mul_assoc,mul_comm (p.p i) z]
      exact ih _ (mul_pos hz (p.pos i)) (weighted_step p A i he)
    next miss =>
      rw [add_zero]
      exact pay_image comp ne rad tail hr hl c hz he (le_of_not_gt (mt sub_pos.mpr miss))

end Passage
end FlagRecovery.Barrier
end

/-! ### StationaryCarrier -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open MeasureTheory Measure Metric

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [IsProbabilityMeasure μ] {r : ℕ}
    {p : Law I} {A : I → E →L[ℝ] E} {b : I → E}

/-- Separate the covering argument from the matrix proof. Any method of
    proving the same finite-horizon first passage can be used here. -/
theorem Stationary.cheap (stat : Stationary μ p A b)
    (exit : ∀ l α : ℝ, 0 < l → 0 < α →
      ∃ n, (opChain p (weighted p A r)).live (fun B => ‖B‖ - l) n 1 < α) :
    Cheap μ r := by
  intro ε C he hC
  obtain ⟨K,comp,tail⟩ := Row.tight (μ := μ) _ (half_pos he)
  obtain ⟨t,ht⟩ := comp.isBounded.subset_closedBall 0
  let R := max t 1
  have hr : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  let L := closedBall (0:E) R
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have small : μ.real Lᶜ ≤ ε/2 :=
    (measureReal_mono (Set.compl_subset_compl.mpr
      (ht.trans (closedBall_subset_closedBall (le_max_left t 1))))).trans tail
  let l := C / (2^r*factor r*R^r)
  have ht' := factor_pos r
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨n,hn⟩ := exit l _ hl (half_pos he)
  have rad (x) (hx : x ∈ L) : ‖x‖ ≤ R := by
    rwa [mem_closedBall, dist_zero_right] at hx
  have initial : pull r (1 : E →L[ℝ] E) = (1:ℝ) • (1 : Form E r →L[ℝ] Form E r) := by
    rw [pull_one,one_smul]
  obtain ⟨X,hX,bill,miss⟩ := stopped_cover stat (isCompact_closedBall _ _)
    (show L.Nonempty from ⟨0,mem_closedBall_self hr.le⟩) rad small hr hl n 0 one_pos initial
  have price : (1:ℝ)*tariff r l R = C := by
    unfold tariff l
    field_simp
  rw [price] at bill
  refine ⟨X,hX,bill,?_⟩
  have bound := miss.trans (le_of_lt (add_lt_add_right hn (ε/2)))
  rw [add_halves] at bound
  simpa using bound

/-- Every stationary probability is carried by a countable union of compact
    sets of zero r-dimensional Hausdorff measure. No contraction or separation
    is needed once the stationary probability exists. -/
theorem Stationary.null_carrier (stat : Stationary μ p A b)
    (hr : 0 < r) (onto : ∀ i, Function.Surjective (A i))
    (test : BelowOrCritical p (fun i => pull r (A i))) :
    ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧
      μ (⋃ j, X j)ᶜ = 0 ∧ hausdorffMeasure (r:ℝ) (⋃ j, X j) = 0 := by
  letI := form_finite (E := E) r
  have inj (i : I) : Function.Injective (pull r (A i)) := pull_injective r (onto i)
  exact (stat.cheap fun _ _ hl he => entropy_passage inj test hl he).carrier hr

end Passage
end FlagRecovery.Barrier
end

/-! ### SeriesCarrier -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open MeasureTheory Measure Address

variable {I E : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (p : Measure I) [IsProbabilityMeasure p]
    (hp : ∀ i, 0 < p.real {i})

/-- Single-letter weights of the actual Bernoulli product. -/
def law : Law I where
  p i := p.real {i}
  pos := hp
  total := sum_weights p

theorem series_carrier
    (A : I → E →L[ℝ] E) (b : I → E)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (small : ∀ i x, ‖A i x‖ ≤ a * ‖x‖)
    {r : ℕ} (hr : 0 < r) (onto : ∀ i, Function.Surjective (A i))
    (test : BelowOrCritical (law p hp) (fun i => pull r (A i))) :
    ∃ X : ℕ → Set E, (∀ j, IsCompact (X j)) ∧
      ((iid p).map (coded (affine (fun i => (A i).toLinearMap) b))) (⋃ j, X j)ᶜ = 0 ∧
        hausdorffMeasure (r:ℝ) (⋃ j, X j) = 0 := by
  obtain ⟨hμ,stat⟩ := series_stationary p (A := fun i => (A i).toLinearMap)
    b ha ha' small
  exact Stationary.null_carrier (p := law p hp) (A := A) (b := b)
    stat hr onto test

end Passage
end FlagRecovery.Barrier
end

/-! ### CriticalObservations -/

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Passage

open MeasureTheory Measure Address

variable {I E : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (p : Measure I) [IsProbabilityMeasure p]
    (hp : ∀ i, 0 < p.real {i})

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]

/-- Actual affine series, arbitrary translations, all locally Lipschitz
    observations into the critical dimension. -/
theorem singular_observation
    (A : I → E →L[ℝ] E) (b : I → E)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (small : ∀ i x, ‖A i x‖ ≤ a * ‖x‖)
    {r : ℕ} (hr : 0 < r) (onto : ∀ i, Function.Surjective (A i))
    (test : BelowOrCritical (law p hp) (fun i => pull r (A i)))
    (f : E → F) (hf : LocallyLipschitz f) (dim : Module.finrank ℝ F = r)
    (ν : Measure F) [ν.IsAddHaarMeasure] :
    ((iid p).map (coded (affine (fun i => (A i).toLinearMap) b))).map f ⟂ₘ ν := by
  obtain ⟨X,comp,full,null⟩ := series_carrier p hp A b ha ha' small hr onto test
  exact volume_image comp full null hf dim ν

/-- The critical distance law is carried by a set of zero length for every prescribed centre.
    This is the equality case and makes no assertion above the threshold. -/
theorem singular_distance
    (A : I → E →L[ℝ] E) (b : I → E)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (small : ∀ i x, ‖A i x‖ ≤ a * ‖x‖)
    (onto : ∀ i, Function.Surjective (A i))
    (test : BelowOrCritical (law p hp) (fun i => pull 1 (A i)))
    (y : E) :
    ((iid p).map (coded (affine (fun i => (A i).toLinearMap) b))).map
      (fun x => dist x y) ⟂ₘ volume := by
  have lip : LipschitzWith 1 (fun x => dist x y) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using abs_dist_sub_le x z y
  exact singular_observation p hp A b ha ha' small (r := 1) one_pos onto test
    (fun x => dist x y) lip.locallyLipschitz
    (by simp) volume

end Passage
end FlagRecovery.Barrier
end
