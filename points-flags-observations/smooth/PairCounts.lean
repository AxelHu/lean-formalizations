import ReturnCounts

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

/-! Second moments of finite families of events. The reference process
need not be defined on the probability space of the original walk. -/

namespace Counts

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : ℕ → Set X}

def sum (A : ℕ → Set X) (I : Finset ℕ) (x : X) :=
  ∑ n ∈ I, (A n).indicator (fun _ => (1 : ℝ)) x

def mean (μ : Measure X) (A : ℕ → Set X) (I : Finset ℕ) :=
  ∑ n ∈ I, μ.real (A n)

def cross (μ : Measure X) (A : ℕ → Set X) (I J : Finset ℕ) :=
  ∑ i ∈ I, ∑ j ∈ J, μ.real (A i ∩ A j)

variable (h : ∀ n, MeasurableSet (A n))
include h

theorem integrable_sum (I : Finset ℕ) : Integrable (sum A I) μ := by
  exact integrable_finset_sum _ (fun n _ => (integrable_const (1 : ℝ)).indicator (h n))

theorem integral_sum (I : Finset ℕ) :
    ∫ x, sum A I x ∂μ = mean μ A I := by
  unfold sum mean
  rw [integral_finset_sum _ (fun n _ => (integrable_const (1 : ℝ)).indicator (h n))]
  exact Finset.sum_congr rfl fun n _ => integral_indicator_one (h n)

omit h [MeasurableSpace X] in
theorem expand (I J : Finset ℕ) (x : X) :
    sum A I x * sum A J x =
      ∑ i ∈ I, ∑ j ∈ J, (A i ∩ A j).indicator (fun _ => (1 : ℝ)) x := by
  unfold sum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [hi,hj]

theorem integrable_cross (I J : Finset ℕ) :
    Integrable (fun x => sum A I x * sum A J x) μ := by
  simp_rw [expand]
  exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _
    fun j _ => (integrable_const (1 : ℝ)).indicator ((h i).inter (h j)))

theorem integral_cross (I J : Finset ℕ) :
    ∫ x, sum A I x * sum A J x ∂μ = cross μ A I J := by
  simp_rw [expand]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _
    fun j _ => (integrable_const (1 : ℝ)).indicator ((h i).inter (h j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => (integrable_const (1 : ℝ)).indicator
    ((h i).inter (h j)))]
  exact Finset.sum_congr rfl fun j _ => integral_indicator_one ((h i).inter (h j))

end Counts
end FlagRecovery.Smooth
