import WHWeight

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight
variable (w : Weight)

def d (s : ℝ) (i : ℕ) : ℝ := max (w.u i) ((w.order s : ℝ) / s)

def D (s : ℝ) (k : ℕ) : ℝ := ∏ i ∈ range k, w.d s i

def Z (s : ℝ) : ℝ :=
  least (w.order s) fun i => w.M i * (s / (w.order s : ℝ))^i

lemma Z_pos {s : ℝ} (hs : 0 < s) : 0 < w.Z s := by
  unfold Z
  obtain ⟨i, hi, he⟩ :=
    least_spec (w.order s) (fun i => w.M i * (s / (w.order s : ℝ))^i)
  rw [he]
  rcases (w.order s).eq_zero_or_pos with hn | hn
  · rw [show i = 0 by omega, pow_zero, mul_one, M_zero]
    norm_num
  exact mul_pos (w.M_pos _) (pow_pos (by positivity) _)

lemma Z_le {s : ℝ} {i : ℕ} (hi : i ≤ w.order s) :
    w.Z s ≤ w.M i * (s / (w.order s : ℝ))^i := least_le hi _

lemma Z_le_one (s : ℝ) : w.Z s ≤ 1 := by
  simpa using w.Z_le (s := s) (Nat.zero_le _)

lemma d_pos (s : ℝ) (i : ℕ) : 0 < w.d s i :=
  lt_of_lt_of_le (w.positive i) (le_max_left _ _)

lemma d_mono (s : ℝ) : Monotone (w.d s) :=
  fun _ _ h => max_le_max (w.mono h) le_rfl

lemma d_mono_scale {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (i : ℕ) :
    w.d t i ≤ w.d s i := by
  apply max_le_max le_rfl
  exact div_le_div₀ (by positivity) (Nat.cast_le.mpr (w.order_mono hs hst)) hs hst

lemma D_pos (s : ℝ) (k : ℕ) : 0 < w.D s k := prod_pos fun i _ => w.d_pos s i

lemma D_succ (s : ℝ) (k : ℕ) : w.D s (k+1) = w.D s k * w.d s k :=
  prod_range_succ _ _

lemma D_mono_scale {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (k : ℕ) :
    w.D t k ≤ w.D s k :=
  prod_le_prod (fun i _ => (w.d_pos t i).le) fun i _ => w.d_mono_scale hs hst i

theorem D_mul (s : ℝ) (j k : ℕ) : w.D s j * w.D s k ≤ w.D s (j+k) := by
  unfold D
  rw [prod_range_add]
  apply mul_le_mul_of_nonneg_left _ (w.D_pos s j).le
  exact prod_le_prod (fun i _ => (w.d_pos s i).le)
    fun i _ => w.d_mono s (Nat.le_add_left i j)

lemma d_summable (s : ℝ) : Summable fun i => 1 / w.d s i :=
  Summable.of_nonneg_of_le (fun i => (one_div_pos.mpr (w.d_pos s i)).le)
    (fun i => one_div_le_one_div_of_le (w.positive i) (le_max_left _ _)) w.summable

theorem length_sum {s : ℝ} (hs : 0 < s) : (∑' i, 1 / w.d s i) ≤ 2*s := by
  let n := w.order s
  rw [← (w.d_summable s).sum_add_tsum_nat_add n, two_mul]
  apply add_le_add
  · rcases n.eq_zero_or_pos with hn|hn
    · simpa [hn] using hs.le
    calc
      _ ≤ ∑ _i ∈ range n, s / (n:ℝ) := by
        apply sum_le_sum
        intro i _
        rw [← inv_div (n:ℝ) s, ← one_div ((n:ℝ) / s)]
        exact one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
      _ = s := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp
  · apply le_trans _ (w.order_lt hs).le
    exact ((summable_nat_add_iff n).mpr (w.d_summable s)).tsum_le_tsum
      (fun i => one_div_le_one_div_of_le (w.positive _) (le_max_left _ _))
      (w.tail_summable n)

lemma d_lower {s : ℝ} (hs : 0 < s) (i : ℕ) : (i:ℝ)+1 ≤ 2*s*w.d s i := by
  apply (div_le_iff₀ (w.d_pos s i)).mp
  calc
    _ = ∑ _j ∈ range (i+1), 1 / w.d s i := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ ∑ j ∈ range (i+1), 1 / w.d s j := by
      apply sum_le_sum
      intro j hj
      exact one_div_le_one_div_of_le (w.d_pos _ _)
        (w.d_mono s (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ ≤ ∑' j, 1 / w.d s j :=
      (w.d_summable s).sum_le_tsum _ (fun j _ => (one_div_pos.mpr (w.d_pos _ j)).le)
    _ ≤ _ := w.length_sum hs

theorem factorial_le {s : ℝ} (hs : 0 < s) (j : ℕ) :
    (j.factorial : ℝ) ≤ (2*s)^j * w.D s j := by
  induction j with
  | zero => simp [D]
  | succ j ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ, D_succ]
    have ht := w.D_pos s j
    exact (mul_le_mul (w.d_lower hs j) ih (by positivity)
      (mul_nonneg (by positivity) (w.d_pos _ _).le)).trans_eq (by ring)

end Weight

end MixedWhitney
