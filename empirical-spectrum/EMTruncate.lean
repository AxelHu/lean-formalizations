import EMCombine

/-! # Truncated powers and the charge threshold on a finite band -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

def retained (x E : ℝ) (m : ℕ) : ℝ := x^(m+1) - (max 0 (x-E))^(m+1)

theorem diff_mono {x y a : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (ha : 0 ≤ a) (m : ℕ) :
    (x+a)^m - x^m ≤ (y+a)^m - y^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdiff : 0 ≤ (x+a)^m - x^m :=
      sub_nonneg.mpr (pow_le_pow_left₀ hx (by linarith) m)
    have h₁ := mul_le_mul hy ih hdiff (hx.trans hy)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_nonneg hx ha) (show x+a ≤ y+a by linarith) m) ha
    rw [pow_succ,pow_succ,pow_succ,pow_succ]
    linarith

theorem retained_window {x E F : ℝ} (hef : E ≤ F) (m : ℕ) :
    retained x E m ≤ retained x F m := by
  unfold retained
  exact sub_le_sub_left
    (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_left hef x)) _) _

theorem retained_mono {x y E : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (he : 0 ≤ E) (m : ℕ) :
    retained x E m ≤ retained y E m := by
  have hmono : ∀ z : ℝ, E ≤ z → z ≤ y → retained z E m ≤ retained y E m := by
    intro z hz hyz
    unfold retained
    rw [max_eq_right (sub_nonneg.mpr hz), max_eq_right (sub_nonneg.mpr (hz.trans hyz))]
    simpa only [sub_add_cancel] using
      diff_mono (sub_nonneg.mpr hz) (sub_le_sub_right hyz E) he (m+1)
  rcases le_total E x with h|h
  · exact hmono _ h hy
  rcases le_total E y with h'|h'
  · apply le_trans _ (hmono _ le_rfl h')
    unfold retained
    rw [max_eq_left (sub_nonpos.mpr h),sub_self,max_self]
    exact sub_le_sub_right (pow_le_pow_left₀ hx h _) _
  · unfold retained
    rw [max_eq_left (sub_nonpos.mpr h),max_eq_left (sub_nonpos.mpr h')]
    exact sub_le_sub_right (pow_le_pow_left₀ hx hy _) _

theorem threshold {s : Finset ℕ} {C : ℕ → ℝ} {w E Y : ℝ} {m : ℕ}
    (hn : s.Nonempty) (hC : ∀ i ∈ s, 0 ≤ C i) (hw : 0 ≤ w) (he : w*s.card ≤ E)
    (h : retained (Y+w) E m < ((m:ℝ)+1)*w*∑ i ∈ s, C i^m) :
    charge s C w Y m := by
  refine ⟨hn,hC,?_⟩
  intro y hy ha
  by_contra! hh
  have h₀ := retained_window (x := y+w) he m
  have h₁ := retained_mono (add_nonneg hy hw) (show y+w ≤ Y+w by linarith)
    (le_trans (by positivity) he) m
  unfold retained at *
  linarith

end Empirical
