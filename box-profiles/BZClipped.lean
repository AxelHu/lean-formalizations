import BZTail

/-! # The short side as a cap on the marginal area -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

def threshold (p z : ℝ) : ℝ := max p (2*p-z)

def clippedArea (p h z : ℝ) : ℝ :=
  let t := min h (threshold p z)
  areaFree t z + p*(h-t)

theorem area_cap_zero {p z : ℝ} (hp : 0 ≤ p) (hz : 0 ≤ z) :
    clippedArea p 0 z = 0 := by
  have hc := hp.trans (le_max_left p (2*p-z))
  simp [clippedArea,threshold,min_eq_left hc,areaFree,hz]

theorem area_before {p x y z : ℝ} (h : x ≤ y) (hc : y ≤ threshold p z) :
    areaFree y z - areaFree x z ≤ p*(y-x) := by
  have d := sub_nonneg.mpr h
  unfold threshold at hc
  rw [le_max_iff] at hc
  unfold areaFree
  split
  next hz =>
    rw [if_pos (h.trans hz)]
    have hp : y ≤ p := by rcases hc with g|g <;> linarith
    linarith [mul_nonneg d (show 0 ≤ 2*p-x-y by linarith)]
  next hn =>
    have hp : y+z ≤ 2*p := by rcases hc with g|g <;> linarith
    split
    next hx =>
      have a := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2*p-z-x by linarith)
      have b := mul_nonneg (show 0 ≤ y-z by linarith) (show 0 ≤ 4*p-y-3*z by linarith)
      linarith only [a,b]
    next =>
      linarith only [mul_nonneg d (show 0 ≤ 4*p-x-y-2*z by linarith)]

theorem area_after {p x y z : ℝ} (h : x ≤ y) (hc : threshold p z ≤ x) :
    p*(y-x) ≤ areaFree y z - areaFree x z := by
  have d := sub_nonneg.mpr h
  obtain ⟨a,b⟩ := max_le_iff.mp hc
  unfold areaFree
  split
  next hz =>
    rw [if_pos (h.trans hz)]
    linarith only [mul_nonneg d (show 0 ≤ y+x-2*p by linarith)]
  next hn =>
    split
    next hx =>
      have l := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ z+x-2*p by linarith)
      have r := mul_nonneg (show 0 ≤ y-z by linarith) (show 0 ≤ y+3*z-4*p by linarith)
      linarith only [l,r]
    next =>
      linarith only [mul_nonneg d (show 0 ≤ x+y+2*z-4*p by linarith)]

end BoxRank
