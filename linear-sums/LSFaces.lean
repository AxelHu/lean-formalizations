import LSBox

/-! A face estimate with an explicit constant independent of the scale. -/
open Finset
open scoped Pointwise
noncomputable section
namespace LinearSums

def faceCost (a : ℝ) (n L : ℕ) : ℕ :=
  16 * 2^(n*L) * dilCost a * dilCost a⁻¹

theorem faceCost_pos (a : ℝ) (n L : ℕ) : 0 < faceCost a n L := by
  have h := dilCost_pos a
  have g := dilCost_pos a⁻¹
  unfold faceCost
  positivity

theorem rectangle_step {a : ℝ} (ha : a ≠ 0) {X : Finset ℝ} {n l L : ℕ}
    (hx : Small X n) (hl : l ≤ L) (T : ℝ) :
    count T (axis a X (l+2)) * count T (axis a X l) ≤
      faceCost a n L * (count T (axis a X (l+1))) ^ 2 := by
  let B := dil a (axis a X l)
  let C := dil (a^(l+1)) X
  have hB : Small B (n*L) :=
    ((hx.axis_bound a l).dilate a).mono (Nat.mul_le_mul_left n hl)
  obtain ⟨S,hS,hs⟩ := hB.cover
  have h₁ : axis a X (l+2) = X + B + C := axis_tail a X (l+1)
  have h₂ : B + C = dil a (axis a X (l+1)) := by
    rw [axis_tail, dil_add, dil_comp, ← pow_succ']
  have hh := face_cross (A := X) (C := C) T hs
  rw [← h₁, h₂, show X+B = axis a X (l+1) from rfl] at hh
  have upper := count_dil a T (axis a X (l+1))
  have lower := count_dil_lower T a ha (axis a X l)
  calc
    _ ≤ count T (axis a X (l+2)) * (count T B * dilCost a⁻¹) :=
      Nat.mul_le_mul_left _ lower
    _ = count T (axis a X (l+2)) * count T B * dilCost a⁻¹ :=
      (mul_assoc _ _ _).symm
    _ ≤ 16 * S.card * count T (axis a X (l+1)) *
         count T (dil a (axis a X (l+1))) * dilCost a⁻¹ :=
      Nat.mul_le_mul_right _ hh
    _ ≤ 16 * 2^(n*L) * count T (axis a X (l+1)) *
         (count T (axis a X (l+1)) * dilCost a) * dilCost a⁻¹ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)) upper)
    _ = _ := by unfold faceCost; ring

def logCount (T : ℝ) (S : Finset ℝ) : ℝ := Real.log (count T S : ℝ)

theorem axis_pos {X : Finset ℝ} {n : ℕ} (hx : Small X n)
    (T a : ℝ) (l : ℕ) : 0 < (count T (axis a X l) : ℝ) := by
  exact Nat.cast_pos.mpr (count_pos _ ⟨_, (hx.axis_bound a l).zero⟩)

theorem log_step {a : ℝ} (ha : a ≠ 0) {X : Finset ℝ} {n l L : ℕ}
    (hx : Small X n) (hl : l ≤ L) (T : ℝ) :
    logCount T (axis a X (l+2)) + logCount T (axis a X l) ≤
    2 * logCount T (axis a X (l+1)) + Real.log (faceCost a n L : ℝ) := by
  have h : (count T (axis a X (l+2)) : ℝ) * count T (axis a X l) ≤
      (faceCost a n L : ℝ) * (count T (axis a X (l+1)) : ℝ) ^ 2 := by
    exact_mod_cast rectangle_step ha hx hl T
  have pos := axis_pos hx T a
  have hp : (0 : ℝ) < faceCost a n L := Nat.cast_pos.mpr (faceCost_pos a n L)
  have hlog := Real.log_le_log (mul_pos (pos (l+2)) (pos l)) h
  rw [Real.log_mul (pos _).ne' (pos _).ne',
      Real.log_mul hp.ne' (pow_ne_zero _ (pos _).ne'), Real.log_pow] at hlog
  simpa only [logCount, Nat.cast_ofNat, add_comm] using hlog

theorem last_difference (g : ℕ → ℝ) (C : ℝ) (n : ℕ) (h₀ : 0 ≤ g 0)
    (hs : ∀ l < n, g (l+2) + g l ≤ 2 * g (l+1) + C) :
    (n : ℝ) * g (n+1) ≤ (n+1 : ℝ) * g n + n * (n+1 : ℝ) / 2 * C := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    have hi := ih (fun l hl => hs l (Nat.lt_succ_of_lt hl))
    have h := mul_le_mul_of_nonneg_left (hs n (Nat.lt_succ_self n))
      (show 0 ≤ (n+1 : ℝ) by positivity)
    rw [Nat.cast_succ]
    linarith

def slope (L : ℕ) : ℝ := ((L:ℝ)+1)/L

def axisCost (a : ℝ) (n L : ℕ) : ℝ :=
  ((L:ℝ)+1) / 2 * Real.log (faceCost a n L : ℝ)

theorem grow_side {a : ℝ} (ha : a ≠ 0) {X : Finset ℝ} {n L : ℕ}
    (hx : Small X n) (hL : 0 < L) (T : ℝ) :
    logCount T (axis a X (L+1)) ≤
      slope L * logCount T (axis a X L) + axisCost a n L := by
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have z : 0 ≤ logCount T (axis a X 0) := Real.log_nonneg (by
    exact_mod_cast (count_pos T (S := axis a X 0) ⟨_, (hx.axis_bound a 0).zero⟩))
  have h := last_difference (fun j => logCount T (axis a X j))
    (Real.log (faceCost a n L : ℝ)) L z
    (fun l h => log_step ha hx h.le T)
  apply (mul_le_mul_iff_right₀ hl).mp
  unfold slope axisCost
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hl.ne']
  linarith

end LinearSums
