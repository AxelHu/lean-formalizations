import Wagers.Channel

/-! # Reading on disjoint portions of a long word -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Wagers
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked

section Endpoint

open Likelihood
variable {Ω : Type*} {T : Ω → Ω} {f : Ω → ℝ} {x : Ω} {l r b : ℝ}

def size (r : ℝ) (n : ℕ) := ⌊r*n⌋₊

def window (l r : ℝ) (n : ℕ) := Finset.Ico (size l n) (size r n)

lemma size_mono (h : l ≤ r) (n : ℕ) : size l n ≤ size r n :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))

lemma size_bound (h : 0 ≤ r) (n : ℕ) : (size r n:ℝ) ≤ r*n :=
  Nat.floor_le (by positivity)

lemma size_large (h : 0 < r) : Tendsto (size r) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h)

lemma size_limit (h : 0 ≤ r) :
    Tendsto (fun n : ℕ ↦ (size r n:ℝ)/n) atTop (𝓝 r) :=
  (tendsto_nat_floor_mul_div_atTop h).comp tendsto_natCast_atTop_atTop

lemma subset (l : ℝ) {u : ℝ} (h : r ≤ u) (n : ℕ) :
    window l r n ⊆ Finset.range (size u n) := fun _ ht ↦
  Finset.mem_range.mpr ((Finset.mem_Ico.mp ht).2.trans_le (size_mono h n))

lemma rescale {f : ℕ → ℝ} (h : 0 ≤ r) (hf : Tendsto (fun n : ℕ ↦ f n / n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ f (size r n) / n) atTop (𝓝 (r*b)) := by
  rcases h.eq_or_lt with hh | hh
  · subst r
    simpa only [size,zero_mul,Nat.floor_zero] using
      ((tendsto_const_nhds (x := f 0)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ((size_limit h).mul (hf.comp (size_large hh))).congr' ?_
  filter_upwards [(size_large hh).eventually (eventually_gt_atTop 0)] with n hn
  have hn' : (size r n:ℝ) ≠ 0 := by positivity
  dsimp
  field_simp

lemma on_window (hl : 0 ≤ l) (hr : l ≤ r)
    (hf : Tendsto (fun n : ℕ ↦ score T f n x / n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ (∑ m ∈ window l r n, f (T^[m] x))/n) atTop
      (𝓝 ((r-l)*b)) := by
  rw [sub_mul]
  refine ((rescale (hl.trans hr) (f := fun n ↦ score T f n x) hf).sub
    (rescale hl (f := fun n ↦ score T f n x) hf)).congr ?_
  intro n
  rw [window,Finset.sum_Ico_eq_sub _ (size_mono hr n), sub_div]
  rfl

end Endpoint

section Periods

open LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {ι : Type*} [Fintype ι] {l r c : ι → ℝ} {R : ℝ}

structure DisjointTimes (l r : ι → ℝ) (R : ℝ) : Prop where
  last : ∀ i, r i ≤ R
  apart : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i

omit [Fintype ι] in
lemma unique_time (h : DisjointTimes l r R) {i j : ι} {n t : ℕ}
    (hi : t ∈ window (l i) (r i) n) (hj : t ∈ window (l j) (r j) n) : i = j := by
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  by_contra hn
  rcases h.apart i j hn with h'|h'
  · exact (hi₂.trans_le (size_mono h' n)).not_ge hj₁
  exact (hj₂.trans_le (size_mono h' n)).not_ge hi₁

variable {E Y A V : Type*}
def combine (l r : ι → ℝ) (F : ι → E → ℝ) (n t : ℕ) (x : E) :=
  ∑ i, if t ∈ window (l i) (r i) n then F i x else 0

lemma single (h : DisjointTimes l r R) (F : ι → E → ℝ) (n t : ℕ) :
    combine l r F n t = (fun _ ↦ 0) ∨ ∃ i, combine l r F n t = F i := by
  by_cases h₁ : ∃ i, t ∈ window (l i) (r i) n
  · obtain ⟨i,hi⟩ := h₁
    refine Or.inr ⟨i,?_⟩
    funext x
    unfold combine
    rw [Finset.sum_eq_single i,if_pos hi]
    · exact fun j _ hji ↦ if_neg (fun hj ↦ hji (unique_time h hj hi))
    simp
  exact Or.inl (funext fun _ ↦ Finset.sum_eq_zero fun i _ ↦ if_neg
    (fun hi ↦ h₁ ⟨i,hi⟩))

theorem sum_combine (h : DisjointTimes l r R) (F : ι → E → ℝ) (n : ℕ) (x : ℕ → E) :
    (∑ t ∈ Finset.range (size R n), combine l r F n t (x t)) =
      ∑ i, ∑ t ∈ window (l i) (r i) n, F i (x t) := by
  unfold combine
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_ite_mem _ _ (fun t ↦ F i (x t)),Finset.inter_eq_right.mpr (subset _ (h.last i) _)]

lemma fair_combine [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace V]
    (h : DisjointTimes l r R) {F : ι → (Y × V) × A → ℝ}
    {K : Kernel Y A} [IsMarkovKernel K]
    (hm : ∀ i, Measurable (F i)) (hf : ∀ i, Fair K (F i)) (n t : ℕ) :
    Measurable (combine l r F n t) ∧ Fair K (combine l r F n t) := by
  rcases single h F n t with he|⟨i,he⟩
  · rw [he]
    exact ⟨measurable_const,fun y z ↦ by simp [mass]⟩
  rw [he]
  exact ⟨hm i,hf i⟩

end Periods

end Wagers
end
