module
public import CommutingLifts.LieProportionsRadius
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Analysis.Complex.Exponential

/-!
# Block concatenation and short-period corrections to the cycle trace
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace TraceWords

/-- Words with r marked slots, each carrying one of p colors. -/
def count (p n r : ℕ) := n.choose r * p ^ r

theorem concatenate (p n r m t : ℕ) :
    count p n r * count p m t ≤ count p (n+m) (r+t) := by
  unfold count
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_choose_eq]
  apply Nat.mul_le_mul_right
  exact single_le_sum (f := fun z : ℕ × ℕ => n.choose z.1 * m.choose z.2)
    (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr (show (r,t).1 + (r,t).2 = r+t by rfl))

theorem independent (p n r b : ℕ) :
    count p n r ^ b ≤ count p (b*n) (b*r) := by
  induction b with
  | zero => simp [count]
  | succ b ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ ih).trans (concatenate _ _ _ _ _)

theorem four {p n r : ℕ} (hp : 2 ≤ p) (hr : 0 < r) (hn : r < n) :
    4 ≤ count p n r := by
  have h : 2 ≤ n.choose r := by
    have := Nat.choose_le_choose r hn
    rw [Nat.choose_succ_self_right] at this
    omega
  have h' : 2 ≤ p^r := hp.trans (by
    simpa using Nat.pow_le_pow_right (by omega : 0 < p) hr)
  exact Nat.mul_le_mul h h'

theorem periodic {p n r b : ℕ} (hp : 2 ≤ p) (hr : 0 < r) (hn : r < n)
    (hb : 2 ≤ b) (hd : b ∣ n) (he : b ∣ r) :
    (count p (n/b) (r/b) : ℝ) ≤ (count p n r : ℝ) * (1/4) ^ (b-1) := by
  have h₁ := Nat.mul_div_cancel' hd
  have h₂ := Nat.mul_div_cancel' he
  have hpos : 0 < r / b := by
    by_contra! h
    have : r / b = 0 := Nat.eq_zero_of_le_zero h
    rw [this, mul_zero] at h₂
    omega
  have hlt : r / b < n / b := by
    apply (Nat.mul_lt_mul_left (by omega : 0 < b)).mp
    rwa [h₁, h₂]
  have ha := four hp hpos hlt
  have hu := independent p (n/b) (r/b) b
  rw [h₁, h₂] at hu
  have hw := Nat.mul_le_mul_left (count p (n/b) (r/b)) (Nat.pow_le_pow_left ha (b-1))
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b)] at hw
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  exact_mod_cast hw.trans hu

theorem fourths (s : Finset ℕ) (hs : ∀ b ∈ s, 2 ≤ b) :
    (∑ b ∈ s, ((1:ℝ)/4) ^ (b-1)) ≤ 1/3 := by
  have h₀ : (0:ℝ) ≤ 1/4 := by norm_num
  have h₁ : (1:ℝ)/4 < 1 := by norm_num
  have hu := (summable_geometric_of_lt_one h₀ h₁).sum_le_tsum
    (insert 0 (s.image (· - 1))) (fun i _ => pow_nonneg h₀ i)
  have hi : Set.InjOn (· - 1 : ℕ → ℕ) s := by
    intro i h j g e
    have := hs i h
    have := hs j g
    dsimp at e
    omega
  have hz : 0 ∉ s.image (· - 1) := by
    intro h
    obtain ⟨b, hb, he⟩ := mem_image.mp h
    have := hs b hb
    omega
  rw [sum_insert hz, sum_image hi, pow_zero, tsum_geometric_of_lt_one h₀ h₁] at hu
  norm_num at hu
  linarith

theorem correction {p n r : ℕ} (hp : 2 ≤ p) (hr : 0 < r) (hn : r < n)
    (s : Finset ℕ) (hs : ∀ b ∈ s, 2 ≤ b ∧ b ∣ n ∧ b ∣ r)
    (u : ℕ → ℝ) (hu : ∀ b ∈ s, |u b| ≤ 1) :
    |∑ b ∈ s, u b * count p (n/b) (r/b)| ≤ count p n r / (3:ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (show (count p n r : ℝ) * (1/3) ≤ count p n r / (3:ℝ) by
    exact le_of_eq (by ring))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (fourths s (fun b hb => (hs b hb).1)) (by positivity : (0:ℝ) ≤ count p n r))
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  obtain ⟨h, hd, he⟩ := hs b hb
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ count p (n/b) (r/b))]
  exact (mul_le_of_le_one_left (by positivity) (hu b hb)).trans (periodic hp hr hn h hd he)

end TraceWords

end LieProportions

end
end CommutingLifts
