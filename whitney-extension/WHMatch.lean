import WHClip

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight
variable (w : Weight)

/-- The earlier scale determines the cost of a partition, the later scale
    determines how many homogeneous terms can occur. -/
theorem sandwich {a s b : ℝ} (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b)
    (j : ℕ) :
    w.order b ≤ w.order s ∧ w.order s ≤ w.order a ∧ w.D b j ≤ w.D s j :=
  ⟨w.order_mono (ha.trans_le has) hsb, w.order_mono ha has,
    w.D_mono_scale (ha.trans_le has) hsb j⟩

lemma eligible {a s : ℝ} (ha : 0 < a) (hsa : s ≤ 11*a)
    {k : ℕ} (hk : 0 < k) (h : k ≤ w.order a) :
    s ≤ 11 * w.R (k-1) :=
  hsa.trans (mul_le_mul_of_nonneg_left (w.order_min ha (by omega)) (by norm_num))

/-- This includes the term k = n, even if neither polynomial has degree n. -/
lemma each {s : ℝ} (hs : 0 < s) {k i : ℕ} (hi : i ≤ k)
    (hr : s ≤ 11 * w.R (k-1)) :
    w.L k ≤ w.M i * (11 * (k:ℝ) / s) ^ (k-i) := by
  apply (w.L_le k hi).trans
  apply mul_le_mul_of_nonneg_left _ (w.M_pos _).le
  apply pow_le_pow_left₀ (div_nonneg (by positivity) (w.R_pos _).le)
  rw [div_le_div_iff₀ (w.R_pos _) hs]
  exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k)).trans_eq (by ring)

/-- The single minimum which cancels the partition cost works
    simultaneously for all degrees k above the intermediate order. -/
lemma simultaneous {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k)
    (hn : w.order s ≤ k) (hr : s ≤ 11*w.R (k-1)) :
    w.L k ≤ (11 * (k:ℝ) / s)^k * w.Z s := by
  unfold Z
  obtain ⟨i,hi,he⟩ :=
    least_spec (w.order s) (fun i => w.M i * (s / (w.order s : ℝ))^i)
  rw [he]
  have hik := hi.trans hn
  apply (w.each hs hik hr).trans
  have hp : 0 < (k:ℝ) := by positivity
  have hpi : (s/(11*(k:ℝ)))^i ≤ (s / (w.order s : ℝ))^i := by
    rcases (w.order s).eq_zero_or_pos with h|h
    · simp [show i = 0 by omega]
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_left hs.le (by positivity)
    linarith [show (w.order s:ℝ) ≤ k by exact_mod_cast hn]
  have hm := w.M_pos i
  calc
    _ = (11 * (k:ℝ) / s)^k * (w.M i * (s/(11*(k:ℝ)))^i) := by
      have hz (v : ℝ) : v^k = v^(k-i) * v^i :=
        by rw [← pow_add, Nat.sub_add_cancel hik]
      rw [hz]
      simp only [div_pow]
      field_simp
    _ ≤ _ := by gcongr

/-- (4.4), with s = H r and x = 7 d h / H. -/
theorem matching_term {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    {k : ℕ} (hk : 0 < k) (hn : w.order s ≤ k) (hr : s ≤ 11*w.R (k-1)) :
    w.L k * (x*s)^k / k.factorial ≤ (11 * Real.exp 1 * x)^k * w.Z s := by
  have hZ := w.Z_pos hs
  calc
    _ ≤ ((11 * (k:ℝ) / s)^k * w.Z s) * (x*s)^k / k.factorial := by
      gcongr
      exact w.simultaneous hs hk hn hr
    _ = ((k:ℝ)^k / k.factorial) * (11*x)^k * w.Z s := by
      rw [div_pow]
      simp only [mul_pow]
      field_simp
    _ ≤ Real.exp (k:ℝ) * (11*x)^k * w.Z s := by
      gcongr
      exact Real.pow_div_factorial_le_exp _ (by positivity) k
    _ = _ := by
      rw [show Real.exp (k:ℝ) = Real.exp 1 ^ k by
        rw [← Real.exp_nat_mul, mul_one]]
      simp only [mul_pow]
      ring

end Weight

end MixedWhitney
