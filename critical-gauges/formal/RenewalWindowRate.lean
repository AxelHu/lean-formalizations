import RenewalWindowShift

/-! The deficit in the product entropy rate equals the supremum of
conditional entropies of individual letters over all finite windows
and all positions. No injectivity assumption is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal.Window

variable {A X : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p]

/-- Each translated window contributes to a different term in the
entropy chain of the long product. No disjointness is required. -/
theorem pack (cost : FiniteLetters p) (f : A → X → X) {j i : ℕ} (hi : i < j)
    (n : ℕ) :
    ((n+1-j : ℕ) : ℝ) * d p f j i ≤ n * letterH p - positionBits p f n := by
  by_cases h : j ≤ n
  · let k := n+1-j
    have avail : i+k ≤ n := by unfold k; omega
    have bound (t : ℕ) (ht : t ∈ Finset.range k) : d p f j i ≤ d p f n (i+t) := by
      have ht' := Finset.mem_range.mp ht
      unfold k at ht'
      have a := translate cost f hi t (n-(t+j))
      rw [Nat.add_sub_of_le (by omega : t+j ≤ n),Nat.add_comm t i] at a
      exact a
    calc
      _ = ∑ _t ∈ Finset.range k, d p f j i := by simp [k]
      _ ≤ ∑ t ∈ Finset.range k, d p f n (i+t) := Finset.sum_le_sum bound
      _ ≤ ∑ t ∈ Finset.range (i+k), d p f n t := by
        rw [Finset.sum_range_add]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => nonneg cost f n _)
      _ ≤ ∑ t ∈ Finset.range n, d p f n t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono avail)
          (fun _ _ _ => nonneg cost f n _)
      _ = _ := chain cost f n
  rw [Nat.sub_eq_zero_of_le (Nat.lt_of_not_ge h),Nat.cast_zero,zero_mul]
  exact sub_nonneg.mpr (position_cost cost f n).2

/-- A single conditional entropy is already a lower bound on the
rate deficit. This follows from packing and the infimum formula. -/
theorem local_le (cost : FiniteLetters p) (f : A → X → X) {j i : ℕ} (hi : i < j) :
    d p f j i ≤ letterH p - rateBits p f := by
  let δ := letterH p - rateBits p f
  have bound (n : ℕ) : n * (d p f j i - δ) ≤ j * δ := by
    have a := pack cost f hi (n+j)
    rw [show n+j+1-j = n+1 by omega,Nat.cast_succ,Nat.cast_add] at a
    have b : ((n+j : ℕ) : ℝ) * rateBits p f ≤ positionBits p f (n+j) := by
      have h : 0 < n+j := by omega
      apply (le_div_iff₀' (show (0:ℝ) < ↑(n+j : ℕ) by exact_mod_cast h)).mp
      have z := (product_subadditive cost f).lim_le_div (bounded_bits p f) h.ne'
      rw [Subadditive.lim] at z
      exact z
    rw [Nat.cast_add] at b
    unfold δ
    linarith only [a,b,nonneg cost f j i]
  by_contra! h
  have pos : 0 < d p f j i - δ := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (j * δ / (d p f j i - δ))
  exact (bound n).not_gt ((div_lt_iff₀ pos).mp hn)

/-- The reverse inequality follows by averaging over all positions
of a fixed window, then taking the product entropy rate. -/
theorem loss_lub (cost : FiniteLetters p) (f : A → X → X) :
    IsLUB {x | ∃ j i : ℕ, i < j ∧ x = d p f j i} (letterH p - rateBits p f) := by
  constructor
  · rintro _ ⟨j,i,h,rfl⟩
    exact local_le cost f h
  intro x hx
  refine le_of_tendsto (tendsto_const_nhds.sub (rate_limit cost f)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have b : ∑ i ∈ Finset.range n, d p f n i ≤ ∑ _i ∈ Finset.range n, x :=
    Finset.sum_le_sum fun i hi => hx ⟨n,i,Finset.mem_range.mp hi,rfl⟩
  rw [chain cost f n,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b
  rw [sub_le_comm,le_div_iff₀' (show (0:ℝ) < n by positivity)]
  linarith only [b]

theorem loss_sup (cost : FiniteLetters p) (f : A → X → X) :
    letterH p - rateBits p f = sSup {x | ∃ j i : ℕ, i < j ∧ x = d p f j i} :=
  ((loss_lub cost f).csSup_eq ⟨_,1,0,Nat.zero_lt_one,rfl⟩).symm

end Renewal.Window
end
