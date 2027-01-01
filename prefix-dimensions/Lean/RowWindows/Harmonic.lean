module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# From a charge on every short interval to an unbounded loss

Use only inequalities in the rationals. Group unit charges first in
ordinary doubling blocks, then in doubling blocks of the exponents.
-/

@[expose] public section
namespace RowWindows.Compare

section
variable {E : ℕ → ℚ}

/-- Accumulate a fixed lower bound by telescoping, with no independence. -/
theorem accumulate (A : ℚ) (i L m : ℕ)
    (h : ∀ j < m, 1 ≤ (E (i+j*L) - E (i+(j+1)*L)) * A) :
    (m : ℚ) ≤ (E i - E (i+m*L))*A := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := ih fun j hj => h j (by omega)
    have h₂ := h m (by omega)
    rw [Nat.cast_succ]
    linarith

theorem harmonic_impossible (C M : ℕ) (hc : 0 < C)
    (hn : ∀ n, 0 ≤ E n) (h₀ : E 0 ≤ 1)
    (h : ∀ n, 1 ≤ (E n - E (n+1)) * (M * ((n:ℚ)+C))) : False := by
  have step : ∀ i, 1 ≤ (E i - E (i+(i+C))) * (2*M : ℚ) := by
    intro i
    let L := i+C
    have hl : (0 : ℚ) < L := by unfold L; positivity
    have hh := accumulate (E := E) ((2*M : ℚ)*L) i 1 L (by
      intro j hj
      rw [Nat.mul_one,Nat.mul_one]
      have he := h (i+j)
      rw [Nat.add_assoc] at he
      have hne : 0 ≤ E (i+j) - E (i+(j+1)) := by
        by_contra! hn
        have hle := mul_nonpos_of_nonpos_of_nonneg hn.le
          (show (0:ℚ) ≤ M * ((↑(i+j):ℚ) + C) by positivity)
        linarith
      have hcomp : (M : ℚ) * (↑(i+j)+C) ≤ 2 * M * ↑L := by
        rw [show L = i+C by rfl,Nat.cast_add,Nat.cast_add]
        have hj' : (j:ℚ) ≤ (i:ℚ) + C := by
          rw [← Nat.cast_add]
          exact Nat.cast_le.mpr hj.le
        nlinarith [mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg (α := ℚ) M)]
      exact he.trans (mul_le_mul_of_nonneg_left hcomp hne))
    rw [Nat.mul_one,← mul_assoc] at hh
    apply le_of_mul_le_mul_right _ hl
    rw [one_mul]
    exact hh
  have large : ∀ m : ℕ, ∃ i, (m:ℚ) ≤ (1-E i) * (2*M : ℚ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0,?_⟩
      rw [Nat.cast_zero]
      exact mul_nonneg (sub_nonneg.mpr h₀) (by positivity)
    | succ m ih =>
      obtain ⟨i,hi⟩ := ih
      refine ⟨i+(i+C),?_⟩
      rw [Nat.cast_succ]
      linarith [step i]
  obtain ⟨i,hi⟩ := large (2*M+1)
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at hi
  linarith [mul_nonneg (hn i) (Nat.cast_nonneg (α := ℚ) M)]

/-- A provable drop in intervals of length k+C inside the kth
doubling block implies a reciprocal charge at its exponent. -/
theorem double_charge (M : ℕ) {N L : ℕ} (hl : 0 < L) (hN : L ≤ N)
    (hdec : Antitone E)
    (h : ∀ i, N ≤ i → i + L ≤ 2*N →
      1 ≤ (E i - E (i+L)) * ((M:ℚ) * N)) :
    1 ≤ (E N - E (2*N)) * (↑(2*M) * (L:ℚ)) := by
  let m := N / L
  have hm : m * L ≤ N := Nat.div_mul_le_self _ _
  have hlt : N < (m+1)*L := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self m)
  have hm' : N ≤ m * (2*L) := by
    have hf := Nat.mul_le_mul_right L ((Nat.le_div_iff_mul_le hl).mpr
      (show 1 * L ≤ N by omega))
    rw [Nat.one_mul] at hf
    change L ≤ m*L at hf
    rw [← mul_assoc,Nat.mul_comm m 2,mul_assoc]
    rw [Nat.add_mul,Nat.one_mul] at hlt
    omega
  have hn := accumulate (E := E) ((M:ℚ)*N) N L m (by
    intro j hj
    rw [Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
    exact h _ (by omega) (by
      have hh := Nat.mul_le_mul_right L (show j+1 ≤ m by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      omega))
  have he : (m:ℚ) ≤ (E N - E (2*N)) * (M * (N:ℚ)) := hn.trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (hdec (by omega : N+m*L ≤ 2*N)) _)
      (by positivity))
  have hq := (Nat.cast_le (α := ℚ)).mpr hm'
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hq
  have hg := hq.trans (mul_le_mul_of_nonneg_right he (by positivity))
  have hp : 0 < (N:ℚ) := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact hg.trans_eq (by ring)

end
end RowWindows.Compare
