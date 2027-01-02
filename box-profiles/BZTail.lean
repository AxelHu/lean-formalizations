import BZMean

/-! # A telescoping area bound for the terminal geometric partition -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

def areaFree (h z : ℝ) : ℝ :=
  if h ≤ z then h^2/2 else (h+z)^2/4 - z^2/2

theorem square_remainder {a m : ℝ} (root : m - a^2 = (a-m)^2)
    (l z : ℝ) : m * ((z+l)^2 - z^2) - 4*((a*l+z)^2/4-z^2/2) =
      (z-(a-m)*l)^2 := by
  have h := congrArg (fun x : ℝ => x*l^2) root
  dsimp at h
  linarith only [h]

theorem area_bellman {a m l z : ℝ} (root : m-a^2 = (a-m)^2)
    (hm : 0 ≤ m) (hl : 0 ≤ l) :
    4 * areaFree (a*l) z ≤ m * ((z+l)^2-z^2) := by
  unfold areaFree
  split
  next h =>
    have q := square_remainder root l (a*l)
    have h1 := sq_nonneg (a*l-(a-m)*l)
    have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg hm hl)
    linarith only [q,h1,h2]
  next =>
    linarith only [square_remainder root l z,sq_nonneg (z-(a-m)*l)]

theorem area_equality {a m l : ℝ} (root : m-a^2 = (a-m)^2) (hm : 0 ≤ m)
    (hl : 0 ≤ l) :
    4 * areaFree (a*l) ((a-m)*l) = m * (((a-m)*l+l)^2-((a-m)*l)^2) := by
  have h := square_remainder root l ((a-m)*l)
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  unfold areaFree
  split
  next hp =>
    have eq : a*l = (a-m)*l := by linarith only [hp,mul_nonneg hm hl]
    rw [← eq] at h ⊢
    linarith
  next => linarith

end BoxRank
