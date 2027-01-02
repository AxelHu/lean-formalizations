module
public import TriplePrice.HighRow

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

variable {p e e' : ℕ} {c c' d d' a b : ℝ}


theorem binary_levels : A 2 = 1 ∧ B 2 = 1/2 ∧ C 2 = 1/4 := by
  norm_num [A,B,C]

theorem binary_active (he : 4 ≤ e) (ha : Active 2 e c d) (hc : 1/4 < c) :
    c+1/2 ≤ d := by
  obtain ⟨h₁,h₂,h₃⟩ := binary_levels
  have h := (active_long (by decide : 2 ≤ 2) he ha (by linarith)).1
  linarith

theorem Ratios.binary_weak (he' : 4 ≤ e') (h : Ratios 2 e e' c c' a b) (hab : b ≤ a) :
    c' ≤ 1/4 := by
  by_contra! hh
  obtain ⟨d,hd,hl⟩ := h.right
  have hi : d ≤ A 2-c' := (mul_le_mul_iff_left₀ h.ha).mp
    (hl.trans (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr h.lt'.le)))
  linarith only [hh,hi,binary_active he' hd hh,binary_levels.1]

/-- No strict assertion about the opposite charge at the kink. -/
theorem Ratios.binary (he : 4 ≤ e) (he' : 4 ≤ e')
    (h : Ratios 2 e e' c c' a b) (hab : b ≤ a) (hc : 1/4 < c) :
    c' ≤ min (1/4) (1-c) ∧ c' < 1-c ∧
      (c' = min (1/4) (1-c) → c'=1/4 ∧ (1-c')*b ≤ (1-c)*a) := by
  have hc' := h.binary_weak he' hab
  obtain ⟨d,hd,hl⟩ := h.left
  obtain ⟨d',hd',hr⟩ := h.right
  have hl' := binary_active he hd hc
  have hr' := active_le (by decide : 2 ≤ 2) hd'
  have hm := h.multiply (h.hc'.le.trans hr') hl hr
  rw [binary_levels.1] at hm hl
  have hh : c' < 1-c := by
    have h₁ := mul_le_mul_of_nonneg_left hr' (by linarith : 0 ≤ d)
    have h₂ := mul_le_mul_of_nonneg_right hl' h.hc'.le
    linarith only [h₁,h₂,hm,h.hc']
  refine ⟨le_min hc' hh.le,hh,?_⟩
  intro h₁
  have h₂ : c'=1/4 := by
    rcases le_total (1/4) (1-c) with hw|hw
    · rwa [min_eq_left hw] at h₁
    · rw [min_eq_right hw] at h₁
      exact (hh.ne h₁).elim
  exact ⟨h₂,le_trans (mul_le_mul_of_nonneg_right (by linarith : 1-c' ≤ d) h.hb.le) hl⟩

end TriplePrice.Charged
