module
public import TriplePrice.RowProducts

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]

variable (H : Level R) {z X α μ ρ v : R} {g k K : ℕ} {c : ℝ}
variable {u u' : ℕ → R}

def topBit (z : R) (g : ℕ) (u u' : ℕ → R) (c : ℝ) (μ Y Z : R) :=
  if c ≤ 1/2 then (divided (z^2) g u' (Y^2) - (Z-1)) * μ
  else row z g 2 u Y μ

def bitGain (c : ℝ) := min (1/4) (1-c)

theorem square_step (z X : R) (hx : X^2 = 1) (k g s j : ℕ) :
    (z^k*((z^g)^s*X*(z^g)^j))^2 =
      (z^2)^k * (((z^2)^g)^s*((z^2)^g)^j) := by
  simp only [mul_pow,hx,mul_one,← pow_mul]
  simp only [Nat.mul_comm 2 k,Nat.mul_comm 2 g,Nat.mul_assoc]
  ring

theorem topBit_close (hk : k < g)
    (hr : BlockRoots H z g u (1/2) (1/4))
    (hr' : BlockRoots H (z^2) g u' 1 (1/2))
    (hx : H.ok (X-1) c) (hxx : X^2=1) (hca : c ≤ 1) (s j : ℕ)
    (hμ : H.ok μ (if c ≤ 1/2 then -1 else -(1/2+c))) :
    let η := z^g
    let L := η^s * X
    H.Close (bitGain c)
      (topBit z g u u' c μ (z^k*L) 1)
      (topBit z g u u' c μ (z^k*(L*η^j)) ((η^2)^j)) := by
  intro η L
  have heq : (z^2)^g = η^2 := by unfold η;rw [← pow_mul, Nat.mul_comm,pow_mul]
  by_cases hd : c ≤ 1/2
  · rw [ite_eq_left hd] at hμ
    have h₁ := translated_change H hk u' hr' (H.near_pow zero_le_one hr'.level s)
      le_rfl (by norm_num) (by norm_num) μ hμ j
    have h₂ : (z^k*L)^2 = (z^2)^k*((z^2)^g)^s := by
      simpa only [pow_zero,mul_one] using square_step z X hxx k g s 0
    have h₃ : (z^k*(L*η^j))^2 = (z^2)^k*(((z^2)^g)^s*((z^2)^g)^j) :=
      square_step z X hxx k g s j
    unfold topBit
    rw [ite_eq_left hd,ite_eq_left hd,h₂,h₃,sub_self,sub_zero,← heq]
    apply Level.Close.weaken (a := 1-1/2)
    · exact h₁
    · exact min_le_of_left_le (by norm_num)
  · rw [ite_eq_right hd] at hμ
    unfold topBit
    rw [ite_eq_right hd,ite_eq_right hd]
    have h₁ : H.ok ((z^g)^(1+1)-1) 1 := by change H.ok (η^2-1) 1;rw [← heq];exact hr'.level
    have h₂ := fixed_high H hk u hr h₁ hx s j (by norm_num) (by norm_num)
      (le_of_not_ge hd) hca μ (by simpa using hμ)
    rw [show (1:ℝ)/2-1/4 = 1/4 by norm_num] at h₂
    exact h₂

end TriplePrice.Charged
