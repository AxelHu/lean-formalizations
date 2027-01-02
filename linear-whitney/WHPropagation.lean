import Mathlib.Analysis.Calculus.Deriv.MeanValue
import WHWeight

noncomputable section
open Set
namespace MixedWhitney
namespace Propagation

variable {u : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {L : ℝ}

/-- A one-sided chain. Here w j is h times the (j+1)-st weight quotient. -/
structure Chain (u : ℕ → ℝ → ℝ) (w : ℕ → ℝ) (L : ℝ) : Prop where
  pos : ∀ i, 0 < w i
  mono : Monotone w
  small : ∀ i, ∀ t ∈ Icc 0 L, u i t ≤ (1/2 : ℝ)^i
  deriv : ∀ i, ∀ t ∈ Icc 0 L, HasDerivAt (u i) (2 * w i * u (i+1) t) t

def Bound (u : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : Prop :=
  ∀ i, u i x ≤ (1/2 : ℝ)^n

def step (w : ℕ → ℝ) (n : ℕ) : ℝ := 1 / (4 * w n)

/-- One transition by backward induction over derivative order. -/
theorem Chain.move (h : Chain u w L) (n : ℕ) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ L) (hs : y - x ≤ step w n)
    (hb : Bound u (n+1) x) : Bound u n y := by
  let b := (1/2 : ℝ)^n
  have hp : 0 < b := by unfold b; positivity
  have hw := h.pos n
  have hm : ∀ i ≥ n, ∀ t ∈ Icc x y, u i t ≤ b := by
    intro i hi t ht
    exact (h.small i t ⟨hx.trans ht.1, ht.2.trans hy⟩).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi)
  have hd (i : ℕ) (hi : i < n) (hh : ∀ t ∈ Icc x y, u (i+1) t ≤ b) :
      ∀ t ∈ Icc x y, u i t ≤ b := by
    intro t ht
    have hp' := h.pos i
    have hinit : u i x ≤ b/2 := by
      simpa only [b, pow_succ, div_eq_mul_inv, one_mul] using hb i
    rcases eq_or_lt_of_le ht.1 with he|he
    · rw [← he]
      linarith
    have hd' (z : ℝ) (hz : z ∈ Icc x t) :
        HasDerivAt (u i) (2 * w i * u (i+1) z) z :=
      h.deriv i z ⟨hx.trans hz.1,(hz.2.trans ht.2).trans hy⟩
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope (u i)
      (fun z => 2 * w i * u (i+1) z) he
      (fun z hz => (hd' z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd' z (Ioo_subset_Icc_self hz))
    have hz0 := hh z ⟨hz.1.le,hz.2.le.trans ht.2⟩
    have hlim : (u i t - u i x)/(t-x) ≤ 2 * w n * b := by
      rw [← hz']
      exact (mul_le_mul_of_nonneg_left hz0 (by positivity : 0 ≤ 2*w i)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.mono hi.le)
          (by norm_num : (0:ℝ) ≤ 2)) hp.le)
    have hz1 : u i t - u i x ≤ b/2 := calc
      _ ≤ 2 * w n * b * (t - x) := (div_le_iff₀ (sub_pos.mpr he)).mp hlim
      _ ≤ 2 * w n * b * step w n :=
        mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 x).trans hs) (by positivity)
      _ = b/2 := by unfold step; field_simp; norm_num
    linarith only [hz1,hinit]
  intro i
  rcases le_total n i with hi | hi
  · exact hm i hi y (right_mem_Icc.mpr hxy)
  · exact Nat.decreasingInduction' (P := fun j => ∀ t ∈ Icc x y, u j t ≤ b)
      (fun j hj _ => hd j hj) hi (hm n le_rfl) y (right_mem_Icc.mpr hxy)

theorem Chain.segment (h : Chain u w L) {n m : ℕ} (hm : n ≤ m)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L)
    (hs : y - x ≤ ∑ j ∈ Finset.Ico n m, step w j)
    (hb : Bound u m x) : Bound u n y := by
  induction m, hm using Nat.le_induction generalizing x with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, sub_nonpos] at hs
    exact hxy.antisymm hs ▸ hb
  | succ m hnm ih =>
    rw [Finset.sum_Ico_succ_top hnm] at hs
    let z := min y (x + step w m)
    have hp : 0 ≤ step w m := by
      have hp' := h.pos m
      unfold step
      positivity
    have hxy' : x ≤ z := le_min hxy (le_add_of_nonneg_right hp)
    have hzy : z ≤ y := min_le_left _ _
    have hz : Bound u m z :=
      h.move m hx hxy' (hzy.trans hy)
        (sub_le_iff_le_add'.mpr (min_le_right _ _)) hb
    apply ih (hx.trans hxy') hzy _ hz
    rcases le_total y (x + step w m) with hle | hge
    · rw [show z = y from min_eq_left hle, sub_self]
      exact Finset.sum_nonneg fun j _ => by
        have hj := h.pos j
        unfold step
        positivity
    · rw [show z = x + step w m from min_eq_right hge]
      linarith

/-- No convergence hypothesis is needed for the finite-distance version. -/
theorem Chain.sign_finite (h : Chain u w L) {n m : ℕ} (hz : ∀ i ≤ m, u i 0 ≤ 0) (hL : 0 ≤ L)
    (hm : n ≤ m) (hs : L ≤ ∑ j ∈ Finset.Ico n m, step w j) :
    Bound u n L := by
  apply h.segment hm (le_refl 0) hL le_rfl (by simpa only [sub_zero] using hs)
  intro i
  rcases le_total i m with hi|hi
  · exact (hz i hi).trans (by positivity)
  exact (h.small i 0 (left_mem_Icc.mpr hL)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi)

end Propagation
end MixedWhitney
