import BZClipped

/-! # A tangent line proof of the clipped estimate -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

theorem area_dom (p h z : ℝ) : clippedArea p h z ≤ areaFree h z := by
  unfold clippedArea
  rcases le_total h (threshold p z) with t|t
  · rw [min_eq_left t]
    simp
  rw [min_eq_right t]
  linarith only [area_after t le_rfl]

theorem area_growth {p z x y : ℝ} (h : x ≤ y) :
    clippedArea p y z ≤ clippedArea p x z + p*(y-x) := by
  unfold clippedArea
  have hm := min_le_min h (le_refl (threshold p z))
  have sl := area_before hm (min_le_right _ _)
  dsimp
  linarith only [sl]

theorem area_linear {p z x y : ℝ} (h : x ≤ y) (ht : threshold p z ≤ x) :
    clippedArea p y z = clippedArea p x z + p*(y-x) := by
  unfold clippedArea
  rw [min_eq_right ht, min_eq_right (ht.trans h)]
  ring

theorem area_strip {p z h : ℝ} (hp : 0 ≤ p) (hz : 0 ≤ z) (hh : 0 ≤ h) :
    clippedArea p h z ≤ p*h := by
  simpa [area_cap_zero hp hz] using area_growth (p := p) (z := z) hh

def upperValue (p a m c w : ℝ) :=
  if w ≤ c then m*w^2/4 else m*c^2/4 + p*a*(w-c)

theorem linear_branch {p a m c w : ℝ} (hw : c ≤ w) :
    upperValue p a m c w = m*c^2/4 + p*a*(w-c) := by
  unfold upperValue
  split
  next h => rw [le_antisymm hw h]; ring
  rfl

end BoxRank
