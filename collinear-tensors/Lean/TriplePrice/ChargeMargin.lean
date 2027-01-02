module
public import TriplePrice.CrossedRatios

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

variable {p e e' : ℕ} {c c' d d' a b : ℝ}


namespace Ratios

theorem weak_side (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hc : B p/2 < c) :
    c' < B p/2 ∧ (c' ≤ C p ∨ c+c' ≤ B p) := by
  have h₁ : C p < B p/2 := by
    linarith [(levels_pos (show 2 ≤ p by omega)).2.2,(level_gaps hp).2]
  by_cases h' : c' ≤ C p
  · exact ⟨h'.trans_lt h₁, Or.inl h'⟩
  have hl := h.both_above hp he he' (h₁.trans hc) (lt_of_not_ge h')
  exact ⟨by linarith,Or.inr hl⟩

theorem interpolation (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hc : B p/2 < c) :
    ((p:ℝ)-1)*c' < A p-c := by
  have ht : 2 ≤ p := by omega
  have h₁ : 0 < (p:ℝ)-1 := by linarith [p_real ht]
  obtain ⟨hA,hB,_⟩ := levels_mul ht
  by_cases h₀ : c ≤ B p
  · have hs : c' < B p := by
      linarith [(h.weak_side hp he he' hc).1,(levels_pos ht).2.1]
    linarith [mul_lt_mul_of_pos_left hs h₁]
  obtain ⟨d,hd,hd₁⟩ := h.left
  obtain ⟨d',hd',hd₁'⟩ := h.right
  have h₂ := h.multiply (h.hc'.le.trans (active_le ht hd')) hd₁ hd₁'
  have h₃ : c+1 < d := by rw [active_one ht hd (lt_of_not_ge h₀)]; exact first_strict ht he _
  have h₄ := mul_le_mul_of_nonneg_left (active_le ht hd') (by linarith [h.hc] : 0 ≤ d)
  have h₅ : c' < A p*(A p-c) := by
    linarith only [h₄,h₂,mul_lt_mul_of_pos_right
      (show 1 < d + (A p-c) by linarith [(levels_pos ht).1]) h.hc']
  have h₆ := mul_lt_mul_of_pos_left h₅ h₁
  calc
    _ < _ := h₆
    _ = (A p*(p-1 : ℝ))*(A p-c) := by ring
    _ = _ := by rw [hA,one_mul]

end Ratios

def m (p : ℕ) (c : ℝ) := min c (B p)
def w (p : ℕ) (c c' : ℝ) := min (B p-c') c

theorem gain_half (hp : 3 ≤ p) (hc : B p/2 ≤ c) :
    C p ≤ gain (B p) (C p) c := by
  have hgap := (level_gaps hp).2
  have ht := (levels_pos (show 2 ≤ p by omega)).2.2
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

theorem gain_far (hp : 3 ≤ p) (hc : B p-C p ≤ c) :
    B p-C p ≤ gain (B p) (C p) c := by
  have hgap := (level_gaps hp).2
  exact le_min le_rfl (le_min hc (by linarith))

/-- Even for p=3 there is a whole C left after the normalization. -/
theorem Ratios.margin (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hc : B p/2 < c) :
    m p c + C p ≤ w p c c' + gain (B p) (C p) (w p c c') := by
  by_cases hs : c ≤ B p-c'
  · unfold w
    rw [min_eq_right hs]
    exact add_le_add (min_le_left ..) (gain_half hp hc.le)
  have h' := (h.weak_side hp he he' hc).2.resolve_right (by linarith)
  have hw : B p-C p ≤ w p c c' := le_min (by linarith) (by linarith)
  have ht : m p c ≤ B p := min_le_right ..
  linarith only [ht,hw,gain_far hp hw,(level_gaps hp).2]

end TriplePrice.Charged
