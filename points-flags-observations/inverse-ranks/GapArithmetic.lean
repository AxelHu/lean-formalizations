import GapProfile
import Mathlib.Algebra.Order.Floor.Ring

/-! ### ProfileCeiling -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Eliminate the floor of the quadratic root from the capacity test.
At most one integer window for X can straddle the last allowed h. -/

variable {b k t q p : ℕ} {δ X : ℝ}

def Fits (b t : ℕ) : Prop :=
  t + b%2 ≤ ((b-1)/2)*(b+(b-1)/2-2)

theorem UnitWindow.inverse (h : UnitWindow δ k) (ht : 0 < t)
    (he : 1-b*δ-t*δ^2 = 0) :
    ∃ X : ℝ, k < X ∧ X < k+1 ∧ b < X ∧ (t:ℝ) = X*(X-b) := by
  let X := 1/δ
  have hx : X*δ = 1 := div_mul_cancel₀ _ h.pos.ne'
  have h₁ : (k:ℝ) < X := (lt_div_iff₀ h.pos).mpr (by linarith [h.before])
  have h₂ : X < k+1 := (div_lt_iff₀ h.pos).mpr (by linarith [h.after])
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  have h₃ : (b:ℝ) < X := (lt_div_iff₀ h.pos).mpr
    (by linarith [mul_pos hp (sq_pos_of_pos h.pos)])
  refine ⟨X, h₁, h₂, h₃, ?_⟩
  apply mul_right_cancel₀ (sq_pos_of_pos h.pos).ne'
  calc
    _ = 1-b*δ := by linarith
    _ = (X*δ)^2-(X*δ)*b*δ := by rw [hx]; ring
    _ = _ := by ring

theorem first_windows (hk : b ≤ k) (hb : 2*q+p ≤ b) (hl : k+2 ≤ b+q)
    (hx : b < X) (hu : X < k+1) (he : (t:ℝ) = X*(X-b)) :
    t+p ≤ q*(k-1) ∨ k = 0 := by
  by_cases hz : k = 0
  · exact Or.inr hz
  left
  have h₁ : (2:ℝ)*q+p ≤ b := by exact_mod_cast hb
  have h₂ : (k:ℝ)+2 ≤ b+q := by exact_mod_cast hl
  have h₃ : (b:ℝ) ≤ k := by exact_mod_cast hk
  have hm : (0:ℝ) ≤ (k:ℝ)+1 := by positivity
  have ht : (t:ℝ) < (k+1:ℝ)*(k+1-b) := by
    rw [he]
    exact mul_lt_mul' hu.le (by linarith) (by linarith) (by positivity)
  have hh : (t:ℝ)+p ≤ (q:ℝ)*((k-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left h₂ hm]
  exact_mod_cast hh

theorem last_windows (hl : b+q ≤ k) (hx : k < X)
    (he : (t:ℝ) = X*(X-b)) : q*k < t := by
  have h₁ : (b:ℝ)+q ≤ k := by exact_mod_cast hl
  have h₂ : (k:ℝ) < X := hx
  have h₃ : (q:ℝ) < X-b := by linarith
  have h₄ : (q:ℝ)*k < t := by
    rw [he, mul_comm (q:ℝ)]
    exact mul_lt_mul' h₂.le h₃ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans_lt h₂)
  exact_mod_cast h₄

theorem capacity_iff (h : UnitWindow δ k) (ht : 0 < t) (he : 1-b*δ-t*δ^2 = 0) :
    Capacity b k t ↔ Fits b t := by
  obtain ⟨X, hx, hu, hb, hw⟩ := h.inverse ht he
  have hk : b ≤ k := by
    have hh : (b:ℝ) < k+1 := hb.trans hu
    have hl : b < k+1 := by exact_mod_cast hh
    omega
  let q := (b-1)/2
  let p := b%2
  change t+p ≤ q*(k-1) ↔ t+p ≤ q*(b+q-2)
  by_cases h₁ : b+q ≤ k
  · have h₂ := last_windows h₁ hx hw
    have h₃ := Nat.mul_le_mul_left q (show k-1 ≤ k by omega)
    have h₄ := Nat.mul_le_mul_left q (show b+q-2 ≤ k by omega)
    omega
  by_cases h₂ : k+2 ≤ b+q
  · have h₃ := first_windows hk (show 2*q+p ≤ b by unfold q p; omega) h₂ hb hu hw
    have h₄ := Nat.mul_le_mul_left q (show k-1 ≤ b+q-2 by omega)
    have := h.lower
    omega
  rw [show b+q-2 = k-1 by omega]

end GapProfile
end

/-! ### ProfileArithmetic -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Integer-only cap and exclusion of repeated integer roots.
The last theorem needs no choice of a floor or a square root. -/

variable {q d b k t j : ℕ} {δ : ℝ}

theorem cap_odd (hq : 0 < q) : Fits (2*q+1) t ↔ t+q+1 ≤ 3*q^2 := by
  unfold Fits
  rw [show (2*q+1-1)/2 = q by omega, show (2*q+1)%2 = 1 by omega]
  have he : q*(2*q+1+q-2) + q = 3*q^2 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, show 2*q+1+q-2+1 = 3*q by omega]
    ring
  omega

theorem cap_even : Fits (2*q+2) t ↔ t ≤ 3*q^2 := by
  unfold Fits
  rw [show (2*q+2-1)/2 = q by omega, show (2*q+2)%2 = 0 by omega,
    show 2*q+2+q-2 = 3*q by omega, add_zero, show q*(3*q) = 3*q^2 by ring]

theorem integer_collision (hp : 0 < δ) (ht : 0 < t) (he : 1-b*δ-t*δ^2 = 0)
    {n : ℕ} (hn : δ*n = 1) : ∃ j : ℕ, t = j*(b+j) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have h₁ : (b:ℝ) < n := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith [mul_pos ht' (sq_pos_of_pos hp)]
  have h₂ : b < n := by exact_mod_cast h₁
  let j := n-b
  have h₃ : b+j = n := Nat.add_sub_of_le h₂.le
  have hm : (t:ℝ) = j*(n:ℝ) := by
    apply mul_right_cancel₀ (sq_pos_of_pos hp).ne'
    calc
      _ = 1-b*δ := by linarith
      _ = (δ*n-b*δ)*(δ*n) := by rw [hn]; ring
      _ = _ := by unfold j; rw [Nat.cast_sub h₂.le]; ring
  exact ⟨j, by rw [h₃]; exact_mod_cast hm⟩

theorem collision_integer (hp : 0 < δ) (he : 1-b*δ-t*δ^2 = 0)
    (hj : t = j*(b+j)) : δ*((b+j:ℕ):ℝ) = 1 := by
  rw [hj, Nat.cast_mul, Nat.cast_add] at he
  have hh : 0 < 1+δ*j := by positivity
  apply mul_right_cancel₀ hh.ne'
  rw [Nat.cast_add]
  linarith

theorem unbroken_window (hp : 0 < δ) (hu : δ < 1)
    (hn : ∀ n : ℕ, δ*n ≠ 1) : ∃ k, UnitWindow δ k := by
  let k := ⌊1/δ⌋₊
  have he : (k:ℝ) ≤ 1/δ := Nat.floor_le (by positivity)
  have h₁ := (le_div_iff₀ hp).mp he
  have h₂ : 1/δ < k+1 := Nat.lt_floor_add_one _
  exact ⟨k, hp, hu, lt_of_le_of_ne (by linarith) (hn k),
    by linarith [(div_lt_iff₀ hp).mp h₂]⟩

theorem arithmetic_negative (hd : 2 ≤ d) (hp : 0 < δ) (hu : δ < 1)
    (ht : 0 < t) (he : 1-b*δ-t*δ^2 = 0) (hn : ¬ ∃ j : ℕ, t = j*(b+j)) :
    Occurs d δ ↔ Fits b t ∧ b+2*t+1 ≤ d := by
  obtain ⟨k, hk⟩ := unbroken_window hp hu (fun _ h => hn (integer_collision hp ht he h))
  rw [negative_dimensions hd hk ht he, capacity_iff hk ht he]

end GapProfile
end

/-! ### ProfileCorrections -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Exactly which integral roots must be omitted from the count?
For a given first dimension the pairs give a simple product equation. -/

variable {d b t j q : ℕ} {δ : ℝ}

theorem collision_fits (hb : 3 ≤ b) :
    Fits b (j*(b+j)) ↔ 2*j+3 ≤ b := by
  let q := (b-1)/2
  let p := b%2
  have h₁ : 0 < q := by unfold q; omega
  change j*(b+j)+p ≤ q*(b+q-2) ↔ 2*j+3 ≤ b
  by_cases hj : j < q
  · have he : (q-1)*(b+(q-1)) + (b-1) = q*(b+q-2) := by
      obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h₁)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (show 0 < b by omega))
      rw [hl, hm, Nat.succ_sub_one, Nat.succ_sub_one,
        show m.succ + l.succ - 2 = m+l by omega]
      simp only [Nat.succ_eq_add_one]
      ring
    have hv := Nat.mul_le_mul (show j ≤ q-1 by omega)
      (show b+j ≤ b+(q-1) by omega)
    have hp : p ≤ b-1 := by unfold p; omega
    have hc : 2*j+3 ≤ b := by unfold q at hj; omega
    exact iff_of_true (by omega) hc
  have hm := Nat.mul_le_mul (show q ≤ j by omega) (show b+q ≤ b+j by omega)
  have hn := Nat.mul_lt_mul_of_pos_left (show b+q-2 < b+q by omega) h₁
  exact iff_of_false (by omega) (by unfold q at hj; omega)

theorem birth_product (hb : 3 ≤ b) (hj : 0 < j) (hd : d = b+2*(j*(b+j))+1) :
    2*d-3 = (2*j+1)*(2*b+2*j-1) ∧
    (Fits b (j*(b+j)) ↔ 3*(2*j+1) < 2*b+2*j-1) := by
  rw [collision_fits hb]
  refine ⟨?_, by omega⟩
  have he : 2*d = (2*j+1)*(2*b+2*j-1)+3 := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [hd, hl, show 2*b+2*l.succ-1 = 2*b+2*l+1 by omega]
    simp only [Nat.succ_eq_add_one]
    ring
  omega

theorem birth_inverse {a e : ℕ} (ha : 1 < a) (he : 3*a < e)
    (hd : 2*d = a*e+3) :
    ∃! p : ℕ × ℕ, 0 < p.2 ∧ 3 ≤ p.1 ∧ Fits p.1 (p.2*(p.1+p.2)) ∧
      d = p.1+2*(p.2*(p.1+p.2))+1 ∧ a = 2*p.2+1 ∧ e = 2*p.1+2*p.2-1 := by
  have hodd : (a%2)*(e%2)%2 = 1 := by rw [← Nat.mul_mod]; omega
  have ha' : a%2 = 1 := by
    by_contra h
    rw [show a%2 = 0 by omega, zero_mul] at hodd
    omega
  rw [ha', one_mul, Nat.mod_mod] at hodd
  let j := a/2
  let b := e/2+1-j
  have hj : 0 < j := by unfold j; omega
  have aeq : a = 2*j+1 := by unfold j; omega
  have beq : e = 2*b+2*j-1 := by unfold b; omega
  have hb : 3 ≤ b := by omega
  have h₁ : 2*d = 2*(b+2*(j*(b+j))+1) := by
    rw [hd, aeq, beq]
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [hl, show 2*b+2*l.succ-1 = 2*b+2*l+1 by omega]
    simp only [Nat.succ_eq_add_one]
    ring
  have h₂ : d = b+2*(j*(b+j))+1 := by omega
  refine ⟨(b,j), ⟨hj, hb, (collision_fits hb).mpr (by omega), h₂, aeq, beq⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨_, hu, _, _, hav, heu⟩
  dsimp only at hu hav heu
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

end GapProfile
end

/-! ### ProfileList -/

noncomputable section

open scoped Classical

namespace GapProfile

open SharpProbe

/-! Final arithmetic classification with all rounding eliminated.
The three alternatives use the reciprocal gap X through δ = 1/X.
The last excludes exactly the integer roots X = b+j. -/

def ArithmeticList (d : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ (
    (∃ b : ℕ, 0 < b ∧ (b < d ∨ d = 2 ∧ b = 2) ∧ δ*b = 1) ∨
    (∃ b c : ℕ, 0 < c ∧ c+2 ≤ b ∧ b ≤ d ∧ 2*c ≤ d ∧
      1 - b*δ + c*δ^2 = 0) ∨
    (∃ b h : ℕ, 3 ≤ b ∧ 0 < h ∧ b+2*h+1 ≤ d ∧ Fits b h ∧
      (¬ ∃ j : ℕ, h = j*(b+j)) ∧ 1 - b*δ - h*δ^2 = 0))

variable {d : ℕ} {δ r : ℝ}

theorem arithmetic_list : Listed d δ ↔ ArithmeticList d δ := by
  unfold Listed ArithmeticList
  refine and_congr_right fun hp => and_congr_right fun hu =>
    or_congr_right (or_congr_right ?_)
  constructor
  · rintro ⟨b, t, k, hb, ht, hd, hw, hc, he⟩
    refine ⟨b, t, hb, ht, hd, (capacity_iff hw ht he).mp hc, ?_, he⟩
    rintro ⟨j, hj⟩
    exact hw.nonintegral (collision_integer hp he hj)
  rintro ⟨b, t, hb, ht, hd, hc, hn, he⟩
  have hu' : δ < 1 := hu.lt_of_ne fun h => by
    rw [h] at he
    have h₁ : (3:ℝ) ≤ b := by exact_mod_cast hb
    linarith [Nat.cast_nonneg (α := ℝ) t]
  obtain ⟨k, hk⟩ := unbroken_window hp hu' (fun _ h => hn (integer_collision hp ht he h))
  exact ⟨b, t, k, hb, ht, hd, hk, (capacity_iff hk ht he).mpr hc, he⟩

theorem gap_arithmetic (hd : 2 ≤ d) : Occurs d δ ↔ ArithmeticList d δ :=
  (classification hd).trans arithmetic_list

theorem noise_arithmetic (hd : 2 ≤ d) : NoiseThreshold d r ↔ ArithmeticList d (2*r) :=
  (noise_spectrum hd).trans arithmetic_list

end GapProfile
end
