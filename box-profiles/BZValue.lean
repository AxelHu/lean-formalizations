import BZSlope

/-! # Bellman bound on both sides of the transition -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

theorem area_step {a m p w z : ℝ}
    (root : m-a^2 = (a-m)^2) (hm : 0 ≤ m) (hl : z ≤ w) :
    clippedArea p (a*(w-z)) z + m*z^2/4 ≤ m*w^2/4 := by
  have hf := area_bellman root hm (sub_nonneg.mpr hl) (z := z)
  linarith only [hf,area_dom p (a*(w-z)) z]

theorem clipped_step {a m p w z c : ℝ} (root : m-a^2 = (a-m)^2)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hp : 0 ≤ p) (hz : 0 ≤ z) (hl : z ≤ w) :
    clippedArea p (a*(w-z)) z + upperValue p a m c z ≤ upperValue p a m c w := by
  rcases le_total w c with hw|hw
  · rw [upperValue, if_pos (hl.trans hw),upperValue,if_pos hw]
    exact area_step root hm hl
  rw [linear_branch hw]
  rcases le_total z c with t|t
  · rw [upperValue,if_pos t]
    have sl := area_growth (p := p) (z := z) (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hw z) ha)
    linarith only [sl,area_step (p := p) root hm t]
  rw [linear_branch t]
  linarith only [area_strip hp hz (mul_nonneg ha (sub_nonneg.mpr hl))]

theorem exact_free_step {a m p l z : ℝ} (root : m-a^2 = (a-m)^2)
    (hm : 0 ≤ m) (hl : 0 ≤ l) (hr : z = (a-m)*l)
    (fit : a*l+z ≤ 2*p) :
    clippedArea p (a*l) z + m*z^2/4 = m*(z+l)^2/4 := by
  have cap : a*l ≤ threshold p z := le_trans (by linarith : a*l ≤ 2*p-z) (le_max_right _ _)
  have hf := area_equality root hm hl
  rw [← hr] at hf
  unfold clippedArea
  rw [min_eq_left cap]
  dsimp
  linarith only [hf]

end BoxRank
