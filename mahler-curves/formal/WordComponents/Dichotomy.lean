import WordComponents.SquareGap
import WordComponents.Two
import WordComponents.Window
import MahlerCurves.Question

/-! The repaired alternative. A single intersection of at most two
whole word equations works simultaneously at every word length. -/

noncomputable section
namespace WordComponents
open Real Filter MahlerCurves
open scoped Topology
variable {Z : Region} {a t : ℝ}

theorem relation_below (h : rate Z < log 4) :
    ∃ (n : ℕ) (u v : PairWord n), u ≠ v ∧ observe Z u = observe Z v := by
  by_contra! he
  have hh (n : ℕ) : H Z n = n * log 4 := by
    rw [← pair_info]
    apply info_equal
    intro i j
    exact ⟨fun h' => by_contra fun hn => he n i j hn h',fun h' => congrArg (observe Z) h'⟩
  apply h.not_ge
  apply ge_of_tendsto (rate_limit Z)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [hh,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem two_with_error (hi : LatticeInput) (ha : a ∈ Set.Ioo 0 1)
    (h : rate {(a,t)} + errorTerm a < log 4) :
    ∃ R : Region, Two R ∧ (a,t) ∈ R ∧
      (∀ n, 0 ≤ H R n - H {(a,t)} n ∧ H R n - H {(a,t)} n ≤ (n:ℝ) * errorTerm a) ∧
      (0 ≤ rate R - rate {(a,t)} ∧ rate R - rate {(a,t)} ≤ errorTerm a) := by
  obtain ⟨Z,hZ⟩ := select_square ha t
  obtain ⟨n,u,v,hn,he⟩ := relation_below
    (show rate Z < log 4 by linarith [(hZ.rate_bound hi).2])
  obtain ⟨R,hR,hsub,_,hh,hr⟩ := two_partitions hZ.broad hZ.dom hn he
  refine ⟨R,hR,hsub hZ.through,?_,?_⟩
  · rw [hh]
    exact hZ.finite hi
  · rw [hr]
    exact hZ.rate_bound hi

theorem two_dichotomy (hi : LatticeInput) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a t : ℝ,
      a ∈ Set.Ioo (0:ℝ) 1 → rate {(a,t)} ≤ cap a - ε →
      BoundedMahler a B ∨
      ∃ R : Region, Two R ∧ (a,t) ∈ R ∧ rate R < cap a - ε/2 := by
  obtain ⟨B,hB,_,hc⟩ := small_cost he
  refine ⟨B,hB,?_⟩
  intro a t ha hp
  by_cases hb : BoundedMahler a B
  · exact Or.inl hb
  have hl : errorTerm a < ε/2 := by
    unfold errorTerm
    split_ifs with hx
    · exact hc _ (le_of_not_ge fun hh => hb ⟨hx,hh⟩)
    · exact half_pos he
  have hm : cap a ≤ log 4 := min_le_left _ _
  obtain ⟨R,hR,hmem,_,hr⟩ := two_with_error hi ha
    (show rate {(a,t)} + errorTerm a < log 4 by linarith)
  exact Or.inr ⟨R,hR,hmem,by linarith [hr.2]⟩

end WordComponents
