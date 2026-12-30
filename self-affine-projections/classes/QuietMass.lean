import GrowthBudget

noncomputable section
namespace FlagRecovery.Density
open Finset

namespace Cells
open Growth Real

variable {Ω : Type*} {T : Tree Ω} {p q : Ω → ℝ} {X : Ω → ℕ → ℝ}
  {n m L : ℕ} {a : ℝ} {Q : Finset Ω}

def quiet (X : Ω → ℕ → ℝ) (q : Ω → ℝ) (a : ℝ) (L n : ℕ) (x : Ω) : ℝ :=
  if 0 < surplus (X x) a n (L-n) then 0 else q x

theorem decomposition (q : Ω → ℝ) (X : Ω → ℕ → ℝ) (a : ℝ) (L n : ℕ) (Q : Finset Ω) :
    rate a * (∑ x ∈ Q, q x) =
      (∑ x ∈ Q, q x * payment (X x) a L n) +
       rate a * ∑ x ∈ Q, quiet X q a L n x := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  unfold quiet payment
  split <;> ring

namespace Law
variable (h : Law T p q X)
include h

theorem restrict {x : Ω} (hx : x ∈ T.root) (a : ℝ) (L n : ℕ) :
    quiet X q a L n x ∈ Set.Icc 0 (q x) := by
  have h₀ := h.event x hx
  unfold quiet
  split <;> simp [h₀]

theorem silent {x : Ω} (hx : x ∈ T.root)
    (a : ℝ) (hm : n+m ≤ L) :
    quiet X q a L n x * X x (n+m) ≤ q x * (exp (m*a) * X x n) := by
  have hq := h.event x hx
  unfold quiet
  split
  next => exact (zero_mul _).le.trans (mul_nonneg hq (mul_nonneg (exp_pos _).le (h.unit hx n).1))
  next hw =>
    obtain h₀|hp := hq.eq_or_lt
    · simp [←h₀]
    exact mul_le_mul_of_nonneg_left
      (no_jump (fun i _ => h.pos hx hp (n+i)) (by omega) hw) hq

theorem local_bound {v : Ω → ℝ} (hv : T.At (n+m) v) (nn : ∀ x ∈ Q, 0 ≤ v x)
    (hQ : Q ∈ T.levels n) {y : Ω} (hy : y ∈ Q) (a : ℝ) (hm : n+m ≤ L) :
    ∑ x ∈ Q, quiet X q a L n x * v x ≤
      (exp (m*a) * X y n) * ∑ x ∈ Q, p x * v x := by
  let f (x : Ω) := v x / X x (n+m)
  have hf : T.At (n+m) f := hv.pair (h.constant (n+m)) (fun u t => u / t)
  let b := exp (m*a) * X y n
  have hb : 0 ≤ b :=
    mul_nonneg (exp_pos _).le (h.unit (T.subset n Q hQ hy) n).1
  calc
    _ ≤ b * (∑ x ∈ Q, q x * f x) := by
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      have hs := T.subset n Q hQ hx
      obtain h₀|hp := (h.event x hs).eq_or_lt
      · simp [quiet, ← h₀]
      have hi := h.silent hs a hm
      have he : X x n = X y n := h.constant n Q hQ x hx y hy
      rw [he] at hi
      have ht := h.pos hs hp (n+m)
      dsimp [f, b]
      rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ ht]
      nlinarith [mul_le_mul_of_nonneg_right hi (nn x hx)]
    _ ≤ _ := by
      rw [h.local_change hf (by omega : n ≤ n+m) hQ]
      apply mul_le_mul_of_nonneg_left _ hb
      apply sum_le_sum
      intro x hx
      have hs := T.subset n Q hQ hx
      dsimp [f]
      by_cases he : X x (n+m) = 0
      · simpa [he] using mul_nonneg (h.ambient x hs).le (nn x hx)
      · rw [mul_assoc, mul_div_cancel₀ _ he]

end Law
end Cells
end FlagRecovery.Density
