import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

/-- The zero-based quotient u j is μ_{j+1} of the paper. -/
structure Weight where
  u : ℕ → ℝ
  positive : ∀ i, 0 < u i
  mono : Monotone u
  summable : Summable fun i => 1 / u i

/-- A minimum with no assumptions on the coefficient sequence. -/
def least (k : ℕ) (v : ℕ → ℝ) : ℝ :=
  (range (k+1)).inf' (nonempty_range_iff.mpr (Nat.succ_ne_zero k)) v

lemma least_le {i k : ℕ} (hi : i ≤ k) (v : ℕ → ℝ) : least k v ≤ v i :=
  inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le hi))

lemma le_least {k : ℕ} {v : ℕ → ℝ} {x : ℝ} (h : ∀ i ≤ k, x ≤ v i) :
    x ≤ least k v :=
  le_inf' _ v fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi))

lemma least_spec (k : ℕ) (v : ℕ → ℝ) : ∃ i ≤ k, least k v = v i := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_inf'
    (nonempty_range_iff.mpr (Nat.succ_ne_zero k)) v
  exact ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), he⟩

namespace Weight
variable (w : Weight)

def M (n : ℕ) : ℝ := ∏ i ∈ range n, w.u i

def R (n : ℕ) : ℝ := ∑' i, 1 / w.u (i+n)

def L (k : ℕ) : ℝ :=
  least k fun i => w.M i * ((k : ℝ) / w.R (k-1)) ^ (k-i)

@[simp] lemma M_zero : w.M 0 = 1 := by simp [M]

lemma M_succ (n : ℕ) : w.M (n+1) = w.M n * w.u n := prod_range_succ _ _

lemma M_pos (n : ℕ) : 0 < w.M n := prod_pos fun i _ => w.positive i

lemma tail_summable (n : ℕ) : Summable fun i => 1 / w.u (i+n) :=
  (summable_nat_add_iff n).mpr w.summable

lemma R_pos (n : ℕ) : 0 < w.R n :=
  (w.tail_summable n).tsum_pos (fun _ => (one_div_pos.mpr (w.positive _)).le) 0
    (one_div_pos.mpr (w.positive _))

lemma R_decomp (n : ℕ) : w.R n = 1 / w.u n + w.R (n+1) := by
  unfold R
  rw [(w.tail_summable n).tsum_eq_zero_add, zero_add]
  congr 1
  exact tsum_congr fun i => by rw [Nat.add_right_comm, Nat.add_assoc]

lemma R_anti : StrictAnti w.R := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  exact (lt_add_of_pos_left _ (one_div_pos.mpr (w.positive n))).trans_eq
    (w.R_decomp n).symm

lemma R_limit : Tendsto w.R atTop (𝓝 0) := tendsto_sum_nat_add (fun i => 1 / w.u i)

lemma R_count (n a : ℕ) : ((a:ℝ)+1) / w.u (n+a) ≤ w.R n := by
  calc
    _ = ∑ _i ∈ range (a+1), 1 / w.u (n+a) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ ∑ i ∈ range (a+1), 1 / w.u (i+n) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact one_div_le_one_div_of_le (w.positive _) (w.mono (by omega))
    _ ≤ _ := (w.tail_summable n).sum_le_tsum _
      (fun _ _ => (one_div_pos.mpr (w.positive _)).le)

lemma exists_tail {s : ℝ} (hs : 0 < s) : ∃ n, w.R n < s :=
  (w.R_limit.eventually_lt_const hs).exists

def order (s : ℝ) : ℕ := if hs : 0 < s then Nat.find (w.exists_tail hs) else 0

lemma order_lt {s : ℝ} (hs : 0 < s) : w.R (w.order s) < s := by
  rw [order, dif_pos hs]
  exact Nat.find_spec (w.exists_tail hs)

lemma order_min {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : n < w.order s) : s ≤ w.R n := by
  rw [order, dif_pos hs] at hn
  exact not_lt.mp (Nat.find_min (w.exists_tail hs) hn)

lemma order_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : w.order t ≤ w.order s := by
  have ht := hs.trans_le hst
  rw [order, dif_pos ht]
  exact Nat.find_min' (w.exists_tail ht) ((w.order_lt hs).trans_le hst)

theorem order_limit : Tendsto w.order (𝓝[>] (0:ℝ)) atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (w.R_pos n))] with s hs hsn
  have ht := (w.order_lt hs).trans hsn
  exact (w.R_anti.lt_iff_gt.mp ht).le

lemma L_le (k : ℕ) {i : ℕ} (hi : i ≤ k) :
    w.L k ≤ w.M i * ((k : ℝ) / w.R (k-1)) ^ (k-i) := least_le hi _

lemma L_le_M (k : ℕ) : w.L k ≤ w.M k := by
  simpa using w.L_le k (le_refl k)

lemma L_pos (k : ℕ) : 0 < w.L k := by
  unfold L
  obtain ⟨i, _, he⟩ := least_spec k (fun j => w.M j * ((k : ℝ) / w.R (k-1)) ^ (k-j))
  rw [he]
  rcases k.eq_zero_or_pos with hk|hk
  · simpa [hk] using w.M_pos i
  exact mul_pos (w.M_pos _) (pow_pos (div_pos (by positivity) (w.R_pos _)) _)

end Weight

end MixedWhitney
