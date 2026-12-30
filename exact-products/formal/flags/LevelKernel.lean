import Shells

/-!
Schur estimate for the mass levels in the common radial test.
Both families can have infinitely many occupied levels, with
no bound on the entropy of the mass distribution.
-/

noncomputable section
namespace FlagRecovery.Level
open Real Finset

def kernel (r : ℝ) (H s t : ℕ) : ℝ :=
  if t ≤ s+H then r^(s+H-t) else 0

variable {r : ℝ} (rp : 0 ≤ r) (rs : r < 1) (H : ℕ)

include rp in
theorem positive (s t : ℕ) : 0 ≤ kernel r H s t := by
  unfold kernel
  split <;> positivity

include rp rs in
theorem line (A : Finset ℕ) (f : ℕ → ℕ) (inj : Set.InjOn f ↑A) :
    (∑ i ∈ A, r^(f i)) ≤ (1-r)⁻¹ := by
  have bound := (summable_geometric_of_lt_one rp rs).sum_le_tsum
    (A.image f) (fun _ _ => by positivity)
  rwa [sum_image inj,tsum_geometric_of_lt_one rp rs] at bound

include rp rs in
theorem row (s : ℕ) (T : Finset ℕ) :
    (∑ t ∈ T, kernel r H s t) ≤ (1-r)⁻¹ := by
  unfold kernel
  rw [← sum_filter]
  apply line rp rs
  intro i hi j hj eq
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  change s+H-i = s+H-j at eq
  omega

include rp rs in
theorem column (t : ℕ) (S : Finset ℕ) :
    (∑ s ∈ S, kernel r H s t) ≤ (1-r)⁻¹ := by
  unfold kernel
  rw [← sum_filter]
  apply line rp rs
  intro i hi j hj eq
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  change i+H-t = j+H-t at eq
  omega

theorem factor {k a b : ℝ} (kp : 0 ≤ k) :
    √(k*a) * √(k*b) = k * (√a * √b) := by
  rw [sqrt_mul kp, sqrt_mul kp, mul_mul_mul_comm, ← sq, Real.sq_sqrt kp]

variable {m v : ℕ → ℝ} (mp : ∀ i, 0 ≤ m i) (vp : ∀ i, 0 ≤ v i)

include rp rs mp vp in
theorem rectangle (S T : Finset ℕ) :
    (∑ p ∈ S ×ˢ T, kernel r H p.1 p.2 * (√(m p.1) * √(v p.2))) ≤
      (1-r)⁻¹ * (√(∑ s ∈ S, m s) * √(∑ t ∈ T, v t)) := by
  let a (p : ℕ × ℕ) := kernel r H p.1 p.2 * m p.1
  let b (p : ℕ × ℕ) := kernel r H p.1 p.2 * v p.2
  have ap (p) : 0 ≤ a p := mul_nonneg (positive rp H _ _) (mp _)
  have bp (p) : 0 ≤ b p := mul_nonneg (positive rp H _ _) (vp _)
  have one : (∑ p ∈ S ×ˢ T, a p) ≤ (1-r)⁻¹ * ∑ s ∈ S, m s := by
    rw [sum_product,mul_sum]
    refine sum_le_sum ?_
    intro s _
    simp only [a, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (row rp rs H s T) (mp s)
  have two : (∑ p ∈ S ×ˢ T, b p) ≤ (1-r)⁻¹ * ∑ t ∈ T, v t := by
    rw [sum_product,sum_comm,mul_sum]
    refine sum_le_sum ?_
    intro t _
    simp only [b, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (column rp rs H t S) (vp t)
  have cs := sum_sqrt_mul_sqrt_le (S ×ˢ T) ap bp
  have final := cs.trans (mul_le_mul (sqrt_le_sqrt one) (sqrt_le_sqrt two)
    (sqrt_nonneg _) (sqrt_nonneg _))
  simpa only [a,b,factor (positive rp H _ _),
    factor (inv_nonneg.mpr (sub_nonneg.mpr rs.le))] using final

end FlagRecovery.Level
