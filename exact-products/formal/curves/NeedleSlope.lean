import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

noncomputable section
namespace FlagRecovery.Curve.Grid
open Set Real Filter


/-! The Schoenberg intercept, written with dyadic truncations.
The error is controlled on each dyadic cell at the matching slope. -/

def snap (k : ℕ) (x : ℝ) := (⌊(2:ℝ)^k*x⌋:ℝ) / 2^k

def drift (n : ℕ) (x : ℝ) := (∑ i ∈ Finset.range n, snap (i+1) x) - n*x

theorem snap_bounds (k : ℕ) (x : ℝ) :
    x-1/(2:ℝ)^k ≤ snap k x ∧ snap k x ≤ x := by
  unfold snap
  have p : 0 < (2:ℝ)^k := by positivity
  constructor
  · rw [le_div_iff₀ p,sub_mul,div_mul_cancel₀ _ p.ne']
    linarith [Int.lt_floor_add_one ((2:ℝ)^k*x)]
  · rw [div_le_iff₀ p,mul_comm x]
    exact Int.floor_le _

theorem drift_mono {x y : ℝ} (h : x ≤ y) (n : ℕ) :
    (n:ℝ)*(x-y) ≤ drift n y - drift n x := by
  have e (i : ℕ) : snap i x ≤ snap i y := by
    unfold snap
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Int.cast_le.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left h (by positivity)))
  have a := Finset.sum_le_sum (s := Finset.range n) (fun i _ => e (i+1))
  unfold drift
  linarith

theorem snap_coarse (i k : ℕ) (ik : i ≤ k) {x y : ℝ}
    (cell : ⌊(2:ℝ)^k*x⌋ = ⌊(2:ℝ)^k*y⌋) : snap i x = snap i y := by
  suffices eq : ⌊(2:ℝ)^i*x⌋ = ⌊(2:ℝ)^i*y⌋ by rw [snap,snap,eq]
  have side (a b : ℝ) (e : ⌊(2:ℝ)^k*a⌋ = ⌊(2:ℝ)^k*b⌋) :
      ⌊(2:ℝ)^i*a⌋ ≤ ⌊(2:ℝ)^i*b⌋ := by
    let p : ℤ := 2^(k-i)
    have c : (p:ℝ)*2^i = 2^k := by
      unfold p
      push_cast
      rw [← pow_add,Nat.sub_add_cancel ik]
    have pp : 0 < (p:ℝ) := by unfold p; positivity
    have l : p*⌊(2:ℝ)^i*a⌋ ≤ ⌊(2:ℝ)^k*a⌋ := by
      rw [Int.le_floor,Int.cast_mul,← c,mul_assoc]
      exact mul_le_mul_of_nonneg_left (Int.floor_le _) pp.le
    rw [e,Int.le_floor,Int.cast_mul,← c,mul_assoc] at l
    exact Int.le_floor.mpr (le_of_mul_le_mul_left l pp)
  exact le_antisymm (side _ _ cell) (side _ _ cell.symm)

theorem drift_cell (k : ℕ) {x y : ℝ}
    (cell : ⌊(2:ℝ)^k*x⌋ = ⌊(2:ℝ)^k*y⌋) :
    drift k x + k*x = drift k y + k*y ∧ |x-y| ≤ 1/(2:ℝ)^k := by
  constructor
  · unfold drift
    rw [sub_add_cancel,sub_add_cancel]
    exact Finset.sum_congr rfl fun i hi => snap_coarse _ k
      (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) cell
  · have a := snap_bounds k x
    have b := snap_bounds k y
    have h := snap_coarse k k le_rfl cell
    exact abs_le.mpr (by constructor <;> linarith [a.1,a.2,b.1,b.2])

theorem tail_bounds {k n : ℕ} (kn : k ≤ n) (x : ℝ) :
    drift k x - 1/(2:ℝ)^k + 1/(2:ℝ)^n ≤ drift n x ∧ drift n x ≤ drift k x := by
  induction n,kn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    obtain ⟨l,h⟩ := snap_bounds (n+1) x
    have eq : drift (n+1) x = drift n x + (snap (n+1) x - x) := by
      unfold drift
      rw [Finset.sum_range_succ]
      push_cast
      ring
    have split : 1/(2:ℝ)^n = 2*(1/(2:ℝ)^(n+1)) := by
      rw [pow_succ]
      field_simp
    constructor <;> linarith [ih.1,ih.2]

theorem thin_slope {k n : ℕ} (kn : k ≤ n) {r x y : ℝ}
    (l : k ≤ r) (u : r ≤ k+1) (cell : ⌊(2:ℝ)^k*x⌋ = ⌊(2:ℝ)^k*y⌋) :
    |(r*x + drift n x) - (r*y + drift n y)| ≤ 2/(2:ℝ)^k := by
  obtain ⟨eq,d⟩ := drift_cell k cell
  obtain ⟨a,b⟩ := tail_bounds kn x
  obtain ⟨c,e⟩ := tail_bounds kn y
  have h : |(r-k)*(x-y)| ≤ 1/(2:ℝ)^k := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith))).trans d
  have v := abs_le.mp h
  rw [show 2/(2:ℝ)^k = 2*(1/(2:ℝ)^k) by ring]
  exact abs_le.mpr (by constructor <;>
    linarith [v.1,v.2,show 0 ≤ 1/(2:ℝ)^n by positivity])

end FlagRecovery.Curve.Grid
