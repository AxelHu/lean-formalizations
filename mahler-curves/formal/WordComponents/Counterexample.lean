import WordComponents.Rationals
import WordComponents.Window

/-! Rational counterexamples for arbitrary Mahler cutoffs. No lattice
estimate or entropy/dimension formula is assumed. -/

noncomputable section
namespace WordComponents
open Real Filter
open scoped Topology Polynomial
variable {m n : ℕ} {x : ℝ} {Z : Region}

theorem rational_algebraic (r : ℚ) : IsAlgebraic ℚ (r:ℝ) := by
  refine ⟨Polynomial.X - Polynomial.C r,Polynomial.X_sub_C_ne_zero r,?_⟩
  simp

theorem dense_failures {l r : ℝ} (h : l < r) (hl : left ≤ l) (hr : r ≤ right)
    (B : ℝ) :
    ∃ q : ℚ, (q:ℝ) ∈ Set.Ioo l r ∧ 10 < q.den ∧
      B < MahlerCurves.measure (MahlerCurves.primitive q) ∧ Failure q := by
  obtain ⟨m,hm⟩ := exists_nat_gt B
  obtain ⟨q,hq,hd⟩ := dense_rational h (max m 10)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hd
  have he : (q:ℝ) ∈ Set.Ioo left right := ⟨hl.trans_lt hq.1,hq.2.trans_le hr⟩
  exact ⟨q,hq,h₂,(hm.trans (Nat.cast_lt.mpr h₁)).trans_le
    (den_le_measure q (rational_algebraic q)),failure_in_window he (faithful_rat q h₂)⟩

theorem counterexample :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℝ, ∃ q : ℚ, ∃ t : ℝ, t ∈ Set.Ioo (0:ℝ) 1 ∧
      (q:ℝ) ∈ Set.Ioo (1/4 : ℝ) (1/2) ∧ (q:ℝ) ∈ Set.Ioo ε (1-ε) ∧
      B < MahlerCurves.measure (MahlerCurves.primitive q) ∧
      rate {((q:ℝ),t)} ≤ cap q - ε ∧
      ∀ Z : Region, Whole Z → ((q:ℝ),t) ∈ Z → cap q + ε ≤ rate Z := by
  refine ⟨eps,margin.1,fun B => ?_⟩
  obtain ⟨q,_,_,hb,hu,hv,ht,hg,hZ⟩ := dense_failures window.2.1 le_rfl le_rfl B
  exact ⟨q,val Q q,ht,hu,hv,hb,hg,hZ⟩

theorem not_whole_dichotomy :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ δ B : ℝ, 0 < δ ∧ ∀ x t : ℝ,
      x ∈ Set.Ioo ε (1-ε) → rate {(x,t)} ≤ cap x - ε →
      MahlerCurves.BoundedMahler x B ∨
      ∃ Z : Region, Whole Z ∧ (x,t) ∈ Z ∧ rate Z ≤ cap x - δ) := by
  rintro h
  obtain ⟨ε,he,hc⟩ := counterexample
  obtain ⟨δ,B,hd,hb⟩ := h ε he
  obtain ⟨q,t,_,_,hv,hm,hp,hz⟩ := hc B
  rcases hb q t hv hp with hq|⟨Z,hZ,hmem,hr⟩
  · exact hm.not_ge hq.2
  · linarith [hz Z hZ hmem]

end WordComponents
