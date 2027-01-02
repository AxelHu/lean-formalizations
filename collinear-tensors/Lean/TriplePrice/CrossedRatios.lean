module
public import TriplePrice.ActiveBounds

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

variable {p e e' : ℕ} {c c' d d' a b : ℝ}


/-- Only the two lower inequalities in the first-order condition for the
crossed optimization are needed. At a kink the left derivative is enough. -/
structure Ratios (p e e' : ℕ) (c c' a b : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hc' : 0 < c'
  lt : c < A p
  lt' : c' < A p
  left : ∃ d, Active p e c d ∧ d*b ≤ (A p-c)*a
  right : ∃ d, Active p e' c' d ∧ d*a ≤ (A p-c')*b

namespace Ratios

theorem swap (h : Ratios p e e' c c' a b) : Ratios p e' e c' c b a :=
  ⟨h.hb,h.ha,h.hc',h.hc,h.lt',h.lt,h.right,h.left⟩

theorem multiply (h : Ratios p e e' c c' a b)
    (hd' : 0 ≤ d')
    (hl : d*b ≤ (A p-c)*a) (hr : d'*a ≤ (A p-c')*b) :
    d*d' ≤ (A p-c)*(A p-c') := by
  have hu := mul_le_mul hl hr (mul_nonneg hd' h.ha.le)
    (mul_nonneg (sub_nonneg.mpr h.lt.le) h.ha.le)
  apply (mul_le_mul_iff_left₀ (mul_pos h.ha h.hb)).mp
  linarith only [hu]

theorem both_above (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hl : C p < c) (hr : C p < c') :
    c+c' ≤ B p := by
  obtain ⟨d,hd,hd₁⟩ := h.left
  obtain ⟨d',hd',hd₁'⟩ := h.right
  have ht : 2 ≤ p := by omega
  have hb := (levels_pos ht).2.1
  have ha := (level_gaps hp).1
  have h1 := (active_long ht he hd hl).1
  have h2 := (active_long ht he' hd' hr).1
  have h3 := h.multiply (h.hc'.le.trans (active_le ht hd'))
    hd₁ hd₁'
  have hh := (mul_le_mul h1 h2 (by linarith [h.hc']) (by linarith [h.hc])).trans h3
  apply (mul_le_mul_iff_left₀ (show 0 < 2*A p-B p by linarith)).mp
  linarith only [hh]

theorem half_left (hp : 3 ≤ p) (he : p+2 ≤ e)
    (h : Ratios p e e' c c' a b) (hc : c = B p/2) :
    b ≤ a ∧ (a=b → e=p+2) := by
  obtain ⟨d,hd,hl⟩ := h.left
  have ht : 2 ≤ p := by omega
  have hC : C p < c := by linarith [(levels_pos ht).2.2, (level_gaps hp).2]
  obtain ⟨hlow,heq⟩ := active_long ht he hd hC
  have hh : A p-c ≤ d := by linarith
  constructor
  · exact (mul_le_mul_iff_right₀ (sub_pos.mpr h.lt)).mp
      ((mul_le_mul_of_nonneg_right hh h.hb.le).trans hl)
  intro hab
  rw [hab] at hl
  have h₁ := (mul_le_mul_iff_left₀ h.hb).mp hl
  exact heq (by linarith)

theorem pivot (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hc : c = B p/2) (hc' : c' = B p/2) :
    a=b ∧ e=p+2 ∧ e'=p+2 := by
  obtain ⟨hb,h1⟩ := h.half_left hp he hc
  obtain ⟨ha,h2⟩ := h.swap.half_left hp he' hc'
  have hab := ha.antisymm hb
  exact ⟨hab,h1 hab,h2 hab.symm⟩

end Ratios
end TriplePrice.Charged
