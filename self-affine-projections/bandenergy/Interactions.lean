import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! ### BandBalance -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! Symmetric sums of interactions with separate mass and energy weights. -/

variable {ι : Type*} [Fintype ι]

def row (K : ι → ι → ℝ) (m : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, K i j * m j

def energy (K : ι → ι → ℝ) (m c : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, K i j * Real.sqrt (m i * c i) * Real.sqrt (m j * c j)

def imbalance (K : ι → ι → ℝ) (m c : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, K i j *
    (Real.sqrt (c i * m j) - Real.sqrt (c j * m i)) ^ 2

private lemma exchange {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℝ) :
    2 * (k * Real.sqrt (a * x) * Real.sqrt (b * y)) +
    k * (Real.sqrt (x * b) - Real.sqrt (y * a)) ^ 2 =
    x * (k * b) + y * (k * a) := by
  rw [sub_sq, Real.sq_sqrt (mul_nonneg hx hb), Real.sq_sqrt (mul_nonneg hy ha)]
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb, Real.sqrt_mul hx, Real.sqrt_mul hy]
  ring

/-- The two orientations of each pair absorb the two square roots exactly. -/
theorem balance {K : ι → ι → ℝ} {m c : ι → ℝ}
    (symm : ∀ i j, K i j = K j i) (hm : ∀ i, 0 ≤ m i) (hc : ∀ i, 0 ≤ c i) :
    2 * energy K m c + imbalance K m c = 2 * ∑ i, c i * row K m i := by
  have swapped : (∑ i, ∑ j, c j * (K i j * m i)) = ∑ i, c i * row K m i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold row
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [symm j i]
  unfold energy imbalance
  calc
    _ = ∑ i, ∑ j, (c i * (K i j * m j) + c j * (K i j * m i)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ =>
        exchange (hm i) (hm j) (hc i) (hc j) (K i j)
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [swapped, two_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

theorem energy_le {K : ι → ι → ℝ} {m c : ι → ℝ}
    (symm : ∀ i j, K i j = K j i) (hK : ∀ i j, 0 ≤ K i j)
    (hm : ∀ i, 0 ≤ m i) (hc : ∀ i, 0 ≤ c i) :
    energy K m c ≤ ∑ i, c i * row K m i := by
  have pos : 0 ≤ imbalance K m c :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hK i j) (sq_nonneg _)
  linarith only [balance symm hm hc, pos]

/-- Only the total of the small-ball majorants enters the uniform estimate. -/
theorem row_bound {K : ι → ι → ℝ} {m c : ι → ℝ} {B C : ℝ}
    (symm : ∀ i j, K i j = K j i) (hK : ∀ i j, 0 ≤ K i j)
    (hm : ∀ i, 0 ≤ m i) (hc : ∀ i, 0 ≤ c i)
    (localMass : ∀ i, row K m i ≤ B)
    (budget : ∑ i, c i ≤ C) (hB : 0 ≤ B) :
    energy K m c ≤ C * B := by
  calc
    _ ≤ ∑ i, c i * row K m i := energy_le symm hK hm hc
    _ ≤ ∑ i, c i * B := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (localMass i) (hc i)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right budget hB

end BandEnergy
end

/-! ### BandLayers -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! Resolved and unresolved transverse frequencies. -/

/-- Upper envelope associated to a sequence of local mass tests.
The tests need neither monotonicity nor a uniform spacing of their radii. -/
def layer (x : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | n+1 => x * layer x a n + (1 - x) * a (n+1)

def profile (x y : ℝ) (n : ℕ) := layer x (fun l => y^l) n

lemma profile_zero (x y : ℝ) : profile x y 0 = 1 := by
  simp [profile, layer]

lemma profile_next (x y : ℝ) (n : ℕ) :
    profile x y (n+1) = x * profile x y n + (1 - x) * y^(n+1) := by
  rw [profile, layer, profile]

lemma layer_mono {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {a b : ℕ → ℝ}
    {n : ℕ} (hab : ∀ l ≤ n, a l ≤ b l) :
    layer x a n ≤ layer x b n := by
  induction n with
  | zero => exact hab 0 le_rfl
  | succ n ih =>
    rw [layer, layer]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih fun l hl => hab l (Nat.le_succ_of_le hl)) hx)
      (mul_le_mul_of_nonneg_left (hab _ le_rfl) (sub_nonneg.mpr hx'))

lemma layer_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {a : ℕ → ℝ}
    {n : ℕ} (ha : ∀ l ≤ n, 0 ≤ a l) :
    0 ≤ layer x a n := by
  induction n with
  | zero => exact ha 0 le_rfl
  | succ n ih =>
    rw [layer]
    exact add_nonneg (mul_nonneg hx (ih fun l hl => ha l (Nat.le_succ_of_le hl)))
      (mul_nonneg (sub_nonneg.mpr hx') (ha _ le_rfl))

lemma layer_scale (x b : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    layer x (fun l => b * a l) n = b * layer x a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer, layer, ih]
    ring

/-- Cancellation for distinct ratios, avoiding a division by a small gap. -/
theorem profile_exact (x y : ℝ) (n : ℕ) :
    (x - y) * profile x y n =
    (1 - y) * x^(n+1) - (1 - x) * y^(n+1) := by
  induction n with
  | zero => rw [profile_zero]; ring
  | succ n ih =>
    rw [profile_next, pow_succ x (n+1), pow_succ y (n+1)]
    linear_combination x * ih

/-- Equal rates have a genuine linear factor in the number of levels. -/
theorem profile_equal (x : ℝ) (n : ℕ) :
    profile x x n = (1 + n * (1 - x)) * x^n := by
  induction n with
  | zero => simp [profile_zero]
  | succ n ih =>
    rw [profile_next, ih, pow_succ, Nat.cast_succ]
    ring

lemma profile_le {x y z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hxz : x ≤ z) (hyz : y ≤ z) (n : ℕ) :
    profile x y n ≤ (1 + n * (1 - x)) * z^n := by
  induction n with
  | zero => simp [profile_zero]
  | succ n ih =>
    rw [profile_next, Nat.cast_succ]
    have hz := hx.trans hxz
    have h1 := sub_nonneg.mpr hx'
    calc
      _ ≤ z * ((1 + n * (1 - x)) * z^n) + (1 - x) * z^(n+1) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyz _) h1)
        exact (mul_le_mul_of_nonneg_left ih hx).trans
          (mul_le_mul_of_nonneg_right hxz (by positivity))
      _ = _ := by rw [pow_succ]; ring

variable {ι : Type*} [Fintype ι]

def kernel (x : ℝ) (W : ℕ → ι → ι → ℝ) (n : ℕ) (i j : ι) : ℝ :=
  layer x (fun l => W l i j) n

lemma row_layer (x : ℝ) (W : ℕ → ι → ι → ℝ) (m : ι → ℝ) (n : ℕ) (i : ι) :
    row (kernel x W n) m i = layer x (fun l => row (W l) m i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer, ← ih]
    unfold row kernel
    simp only [layer, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem multilayer {x y B C : ℝ} {n : ℕ} {W : ℕ → ι → ι → ℝ} {m c : ι → ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hB : 0 ≤ B)
    (symm : ∀ l ≤ n, ∀ i j, W l i j = W l j i)
    (hW : ∀ l ≤ n, ∀ i j, 0 ≤ W l i j)
    (hm : ∀ i, 0 ≤ m i) (hc : ∀ i, 0 ≤ c i)
    (balls : ∀ l ≤ n, ∀ i, row (W l) m i ≤ B * y^l)
    (budget : ∑ i, c i ≤ C) :
    energy (kernel x W n) m c ≤ C * (B * profile x y n) := by
  have sym : ∀ i j, kernel x W n i j = kernel x W n j i := by
    intro i j
    apply le_antisymm
    · exact layer_mono hx hx' fun l hl => (symm l hl i j).le
    · exact layer_mono hx hx' fun l hl => (symm l hl j i).le
  have hK : ∀ i j, 0 ≤ kernel x W n i j := fun i j =>
    layer_nonneg hx hx' fun l hl => hW l hl i j
  have hp : 0 ≤ profile x y n :=
    layer_nonneg hx hx' fun l _ => pow_nonneg hy l
  refine row_bound sym hK hm hc ?_ budget (mul_nonneg hB hp)
  intro i
  rw [row_layer, profile, ← layer_scale]
  exact layer_mono hx hx' fun l hl => balls l hl i

end BandEnergy
end
