import FJStep

noncomputable section
open Set
namespace FlatJets
namespace Propagation

variable {u : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {L : ℝ}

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
theorem Chain.flat_finite (h : Chain u w L) (hz : ∀ i, u i 0 = 0) (hL : 0 ≤ L)
    {n m : ℕ} (hm : n ≤ m) (hs : L ≤ ∑ j ∈ Finset.Ico n m, step w j) :
    Bound u n L := by
  apply h.segment hm (le_refl 0) hL le_rfl (by simpa only [sub_zero] using hs)
  intro i
  rw [hz i, abs_zero]
  positivity

/-- Bang-type decay with the strict tail. The summability argument
    is separate from the calculus in Chain.move. -/
theorem Chain.flat_tail (h : Chain u w L) (hz : ∀ i, u i 0 = 0) (hL : 0 ≤ L)
    (n : ℕ) (hs : Summable fun j => step w (n + j))
    (ht : L < ∑' j, step w (n + j)) :
    |u 0 L| ≤ (1/2 : ℝ)^n := by
  obtain ⟨m, hm⟩ := (hs.tendsto_sum_tsum_nat.eventually_const_lt ht).exists
  have hsum : L ≤ ∑ j ∈ Finset.Ico n (n + m), step w j := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact le_of_lt hm
  exact h.flat_finite hz hL (Nat.le_add_right _ _) hsum 0

end Propagation
end FlatJets
