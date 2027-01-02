module
public import TriplePrice.ActiveNumbers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace TriplePrice.Charged
open Finset

variable {p e : ℕ} {β x y t : ℝ}

def series (p : ℕ) (x : ℝ) := ∑ i ∈ range p, x^i
def spread (p : ℕ) (x y t : ℝ) :=
  series p x * series p (y*t) - series p (x*t) * series p y

def pairGap (x y t : ℝ) (i j : ℕ) := (x^i*y^j - x^j*y^i)*(t^j-t^i)

theorem spread_sum (p : ℕ) (x y t : ℝ) :
    2*spread p x y t = ∑ i ∈ range p, ∑ j ∈ range p, pairGap x y t i j := by
  let f (i j : ℕ) := x^i * (y*t)^j - (x*t)^i*y^j
  have hf : spread p x y t = ∑ i ∈ range p, ∑ j ∈ range p, f i j := by
    simp only [spread,series,sum_mul_sum,f,sum_sub_distrib]
  rw [hf,two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [pairGap,f,mul_pow]
  ring

theorem pairGap_nonneg (hy : 0 ≤ y) (hxy : y ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (i j : ℕ) : 0 ≤ pairGap x y t i j := by
  have aux {l k : ℕ} (hk : k ≤ l) : x^k*y^l ≤ x^l*y^k := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add,pow_add]
    calc
      _ = x^k*y^k*y^d := by ring
      _ ≤ x^k*y^k*x^d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy _)
        (mul_nonneg (pow_nonneg (hy.trans hxy) _) (pow_nonneg hy _))
      _ = _ := by ring
  rcases le_total j i with h|h
  · exact mul_nonneg (sub_nonneg.mpr (aux h)) (sub_nonneg.mpr (pow_le_pow_of_le_one ht ht' h))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (aux h))
    (sub_nonpos.mpr (pow_le_pow_of_le_one ht ht' h))

/-- Two digits give a lower bound for every larger alphabet. -/
theorem spread_lower (hp : 2 ≤ p) (hy : 0 ≤ y) (hxy : y ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (x-y)*(1-t) ≤ spread p x y t := by
  have heq : (x-y)*(1-t) = spread 2 x y t := by
    simp only [spread,series,sum_range_succ,sum_range_zero,pow_zero,pow_one]
    ring
  rw [heq,← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2),spread_sum,spread_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hp)
    fun i _ _ => sum_nonneg fun j _ => pairGap_nonneg hy hxy ht ht' i j)
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (range_mono hp)
    fun j _ _ => pairGap_nonneg hy hxy ht ht' i j

theorem series_pos (hp : 2 ≤ p) (hx : 0 < x) : 0 < series p x :=
  sum_pos (fun _ _ => pow_pos hx _) ⟨0,mem_range.mpr (by omega)⟩

end TriplePrice.Charged
