import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Approximate additivity with square root error. A balanced binary
partition makes the error summable per letter. Comparing multiples
then gives a quantitative limit without a stationarity assumption. -/

noncomputable section
namespace Critical.SquareDefect
open Real Filter Topology

def width (n : ℕ) := √(n : ℝ)

theorem balanced {m n : ℕ} (p : m ≤ 2*n) (q : n ≤ 2*m) :
    8*width (m+n) ≤ 7*(width m + width n) := by
  have t {i j : ℕ} (h : j ≤ 2*i) : 4*width (i+j) ≤ 7*width i := by
    have le : (j:ℝ) ≤ 2*(i:ℝ) := by exact_mod_cast h
    have a := sq_sqrt (Nat.cast_nonneg (α := ℝ) i)
    have b := sq_sqrt (Nat.cast_nonneg (α := ℝ) (i+j))
    rw [Nat.cast_add] at b
    unfold width
    rw [Nat.cast_add]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [a,b,le,Nat.cast_nonneg (α := ℝ) i]
  have s := t p
  rw [Nat.add_comm n m] at s
  linarith only [s,t q]

variable {f : ℕ → ℝ} {C : ℝ}

def Bound (f : ℕ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ m n : ℕ, 0 < m → 0 < n →
    |f (m+n) - f m - f n| ≤ C * width (m+n)

theorem Bound.multiple (h : Bound f C) {n : ℕ} (pn : 0 < n) (k : ℕ) (pk : 0 < k) :
    |f (k*n) - (k:ℝ)*f n| ≤ 7*C*((k:ℝ)*width n - width (k*n)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases e : k = 1
    · simp [e]
    let a := k/2
    let b := k - a
    have u : k = a+b := by dsimp [a,b]; omega
    have pa : 0 < a := by dsimp [a]; omega
    have pb : 0 < b := by dsimp [b,a]; omega
    have t := ih a (by omega) pa
    have s := ih b (by omega) pb
    have r := h.2 (a*n) (b*n) (Nat.mul_pos pa pn) (Nat.mul_pos pb pn)
    have l : a*n ≤ 2*(b*n) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right n (by dsimp [a,b]; omega)
    have m : b*n ≤ 2*(a*n) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right n (by dsimp [a,b]; omega)
    have d := mul_le_mul_of_nonneg_left (balanced l m) h.1
    rw [u,Nat.add_mul,Nat.cast_add]
    rw [abs_le] at r s t ⊢
    constructor <;> linarith only [d,r.1,r.2,t.1,t.2,s.1,s.2]

theorem Bound.slope (h : Bound f C) {n k : ℕ} (pn : 0 < n) (pk : 0 < k) :
    |f (k*n)/(k*n:ℕ) - f n/n| ≤ 7*C/width n := by
  have a : (0:ℝ) < n := by exact_mod_cast pn
  have b : (0:ℝ) < k := by exact_mod_cast pk
  have s : 0 < width n := sqrt_pos_of_pos a
  have e : width n ^ 2 = (n:ℝ) := sq_sqrt a.le
  have en : (f (k*n)/(k*n:ℕ) - f n/n) =
      (f (k*n) - (k:ℝ)*f n) / ((k:ℝ)*n) := by
    rw [Nat.cast_mul]
    field_simp
  rw [en,abs_div,abs_of_pos (mul_pos b a),div_le_iff₀ (mul_pos b a)]
  have calcRight : 7*C/width n*((k:ℝ)*n) = 7*C*((k:ℝ)*width n) := by
    rw [← e]
    field_simp
  rw [calcRight]
  exact (h.multiple pn k pk).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (sqrt_nonneg _)) (mul_nonneg (by norm_num) h.1))

theorem Bound.slopes (h : Bound f C) {m n : ℕ} (pm : 0 < m) (pn : 0 < n) :
    dist (f m/m) (f n/n) ≤ 7*C/width m + 7*C/width n := by
  have x := h.slope pm pn
  rw [Nat.mul_comm n m,abs_sub_comm] at x
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans (add_le_add x (h.slope pn pm))

theorem Bound.limit (h : Bound f C) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => f n/n) atTop (𝓝 L) ∧
      ∀ n : ℕ, 0 < n → |f n/n-L| ≤ 7*C/width n := by
  have t : Tendsto (fun n : ℕ => 7*C/width n) atTop (𝓝 0) :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have c : CauchySeq (fun n : ℕ => f n/n) := by
    rw [Metric.cauchySeq_iff]
    intro ε e
    obtain ⟨N,hN⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (half_pos e)))
    refine ⟨N+1,?_⟩
    intro m pm n pn
    apply lt_of_le_of_lt (h.slopes (by omega : 0 < m) (by omega : 0 < n))
    linarith only [hN m (by omega),hN n (by omega)]
  obtain ⟨L,lim⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨L,lim,?_⟩
  intro n pn
  rw [← Real.dist_eq]
  have a := (tendsto_const_nhds (x := f n/n)).dist lim
  have b := (tendsto_const_nhds (x := 7*C/width n)).add t
  rw [add_zero] at b
  apply le_of_tendsto_of_tendsto a b
  exact (eventually_gt_atTop 0).mono (fun _ m => h.slopes pn m)

end Critical.SquareDefect
