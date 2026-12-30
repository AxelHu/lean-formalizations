import NeedleScale

noncomputable section
namespace FlagRecovery.Curve.Grid
open Set Real Filter


/-! At horizontal row j we use k = floor(j/2^n) binary digits of
the slope. The subsequent dyadic digits produce a small oscillation. -/

def bucket (n k i : ℕ) := ⌊(2:ℝ)^k * slope n i⌋

theorem bucket_range {n i : ℕ} (hi : i < targets n) (k : ℕ) :
    0 ≤ bucket n k i ∧ bucket n k i < 2^k := by
  have b := slope_ok hi
  exact ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) b.1),
    Int.floor_lt.mpr (by push_cast; exact mul_lt_of_lt_one_right (by positivity) b.2)⟩

theorem choose_depth {n j : ℕ} (row : j < rows n) :
    ∃ k : ℕ, k ≤ n ∧ (k:ℝ) ≤ rowParam n j ∧ rowParam n j ≤ k+1 := by
  refine ⟨j/2^n,((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^n)).mpr row).le,?_⟩
  unfold rowParam
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have h1 : j/2^n * 2^n ≤ j := Nat.div_mul_le_self _ _
  have h2 : j ≤ (j/2^n+1)*2^n := by
    have a := Nat.mod_add_div j (2^n)
    have b := Nat.mod_lt j (by positivity : 0 < 2^n)
    rw [add_mul,one_mul,mul_comm (j/2^n)]
    omega
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem compress {n j i t k : ℕ} (h : 3 ≤ n) (kn : k ≤ n)
    (l : (k:ℝ) ≤ rowParam n j) (u : rowParam n j ≤ k+1)
    (e : bucket n k i = bucket n k t) :
    |ordinate n j i - ordinate n j t| ≤ 34*2^(n-k) := by
  have b := abs_le.mp (thin_slope (x := slope n i) (y := slope n t) kn l u e)
  have a := abs_le.mp (raw_gap n j i)
  have c := abs_le.mp (raw_gap n j t)
  rw [dist_formula h] at a c
  have p : 0 ≤ (16:ℝ)*2^n := by positivity
  have z : (16:ℝ)*2^n*(2/2^k) = 32*2^(n-k) := by
    have a : (2:ℝ)^(n-k)*2^k = 2^n := by rw [← pow_add,Nat.sub_add_cancel kn]
    rw [← mul_div_assoc]
    apply (div_eq_iff (by positivity)).mpr
    linarith only [a]
  have pos : 1 ≤ (2:ℝ)^(n-k) := one_le_pow₀ (by norm_num)
  have v : |(ordinate n j i:ℝ) - ordinate n j t| ≤ 34*(2:ℝ)^(n-k) := by
    exact abs_le.mpr (by constructor <;> linarith only [a.1,a.2,c.1,c.2,pos,z,
      mul_le_mul_of_nonneg_left b.1 p,mul_le_mul_of_nonneg_left b.2 p])
  exact_mod_cast v

end FlagRecovery.Curve.Grid
