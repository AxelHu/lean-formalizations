module
public import TriplePrice.ActiveNumbers

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

variable {p e e' : ℕ} {c c' d d' a b : ℝ}


theorem active_one (hp : 2 ≤ p) (hd : Active p e c d) (h : B p < c) :
    d = c + ((e : ℝ)-1)/p := by
  obtain ⟨j,hj,_,hj',rfl⟩ := hd
  have h1 : j = 1 := by
    by_contra hn
    have h₀ := (levels_pos hp).2.1.trans h
    have hl : (p:ℝ) ≤ (p:ℝ)^(j-1) := by
      simpa using pow_le_pow_right₀ (a := (p : ℝ)) (by linarith [p_real hp]) (by omega : 1 ≤ j-1)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hl h₀.le).trans hj'))
      ((div_lt_iff₀ (p_pos hp)).mp h)
  simp [h1]

theorem first_two (hp : 2 ≤ p) (hd : Active p e c d) (h : C p < c) :
    d = c + ((e:ℝ)-1)/p ∨ d = activeTwo p e c := by
  obtain ⟨j,hj,_,hj',rfl⟩ := hd
  have h1 : j ≤ 2 := by
    by_contra hn
    have h₀ := (levels_pos hp).2.2.trans h
    have hl : (p:ℝ)^2 ≤ (p:ℝ)^(j-1) :=
      pow_le_pow_right₀ (by linarith [p_real hp]) (by omega)
    have ht := (div_lt_iff₀ (p_pos hp)).mp (show A p / p < c*p from
      (div_lt_iff₀ (p_pos hp)).mp h)
    linarith only [ht,(mul_le_mul_of_nonneg_left hl h₀.le).trans hj']
  rcases show j = 1 ∨ j = 2 by omega with rfl | rfl
  · left
    simp
  · right
    simp [activeTwo]

theorem first_strict (hp : 2 ≤ p) (he : p+2 ≤ e) (c : ℝ) :
    c + 1 < c + ((e:ℝ)-1)/p := by
  have hi : (p:ℝ)+2 ≤ e := by exact_mod_cast he
  exact add_lt_add_right ((lt_div_iff₀ (p_pos hp)).mpr (by linarith)) _

theorem active_long (hp : 2 ≤ p) (he : p+2 ≤ e) (hd : Active p e c d) (h : C p < c) :
    c + A p - B p ≤ d ∧ (d = c + A p - B p → e = p+2) := by
  rcases first_two hp hd h with h'|h'
  · have ha : A p ≤ 1 := (div_le_iff₀ (show 0 < (p:ℝ)-1 by linarith [p_real hp])).mpr
      (by linarith [p_real hp])
    have hh : c + A p - B p < d := by
      linarith only [h', first_strict hp he c, ha, (levels_pos hp).2.1]
    exact ⟨hh.le,fun h1 => (hh.ne' h1).elim⟩
  · have hm : d-(c+A p-B p) = linearCost p e := by
      rw [h',activeTwo,linearCost]
      ring
    obtain ⟨h₀,h₁,_⟩ := sign_cost hp e
    exact ⟨sub_nonneg.mp ((h₀.mpr he).trans hm.ge),fun hh => h₁.mp (hm.symm.trans (sub_eq_zero.mpr hh))⟩

theorem strict_over_half (hp : 3 ≤ p) (hd : Active p e c d) (h : B p/2 < c)
    (he : p+2 ≤ e) : A p - c < d := by
  have ht : 2 ≤ p := by omega
  have hc : C p < c := by linarith [(level_gaps hp).2, (levels_pos ht).2.2]
  linarith [(active_long ht he hd hc).1]

end TriplePrice.Charged
