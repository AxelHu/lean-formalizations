import ChartError
import UniformEscape

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set Metric MvPolynomial
open scoped Topology

variable {ι κ ν : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν]

theorem either_large (u v b : ℝ) (h : b ≤ |u-v|) : b / 2 ≤ |u| ∨ b / 2 ≤ |v| := by
  have h' : |u-v| ≤ |u| + |v| := abs_sub _ _
  by_contra! hsmall
  linarith [hsmall.1, hsmall.2]

theorem two_anchors (P : Matrix κ ι (MvPolynomial ν ℝ)) (J : κ → ι)
    (hi : Function.Injective J) (j : κ) {a : ι} (ha : J j < a)
    {s : ι → ℝ} (hp : ∀ i, 0 < s i) {K b : ℝ} (hk : 1 ≤ K)
    (z : ν → ℝ) (hz : ‖z‖ ≤ K)
    (hm : b ≤ |(cols (P.map (eval z)) (Function.update J j a)).det|) :
    ∃ y : ν ⊕ Lower ι → ℝ, ‖y‖ ≤ K ∧ s a / s (J j) * b / 2 ≤ |eval y (zoom P s J)| := by
  let u := Sum.elim z (axis (J j) a 1)
  let v := Sum.elim z (0 : Lower ι → ℝ)
  have eq : eval u (zoom P s J) - eval v (zoom P s J) =
      s a / s (J j) * (cols (P.map (eval z)) (Function.update J j a)).det := by
    unfold u v
    rw [eval_zoom, eval_zoom, single_root _ _ J hi j ha, mul_one]
  have hr := div_pos (hp a) (hp (J j))
  have h : s a / s (J j) * b ≤ |eval u (zoom P s J) - eval v (zoom P s J)| := by
    rw [eq, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hm hr.le
  rcases either_large _ _ _ h with hu|hv
  · refine ⟨u, (pi_norm_le_iff_of_nonneg (show 0 ≤ K by linarith)).2 ?_, hu⟩
    rintro (i|p)
    · exact (norm_le_pi_norm z i).trans hz
    · simp only [u, Sum.elim_inr, axis]
      split <;> simp <;> linarith
  · refine ⟨v, (pi_norm_le_iff_of_nonneg (show 0 ≤ K by linarith)).2 ?_, hv⟩
    rintro (i|p)
    · exact (norm_le_pi_norm z i).trans hz
    · simp [v]
      linarith

def front (y : ν ⊕ Lower ι → ℝ) (i : ν) := y (Sum.inl i)
def back (y : ν ⊕ Lower ι → ℝ) (l : Lower ι) := y (Sum.inr l)

theorem small_value (P : Matrix κ ι (MvPolynomial ν ℝ))
    {s : ι → ℝ} (hp : ∀ i, 0 < s i) (hs : Antitone s) (J : κ → ι)
    (y : ν ⊕ Lower ι → ℝ) {K L ε : ℝ} (hk : 1 ≤ K) (hl : K ≤ L)
    (hy : ‖y‖ ≤ K) (he : 0 ≤ ε)
    (hP : ∀ i j, |eval (front y) (P i j)| ≤ L)
    (Q : Matrix κ ι ℝ) (hQ : ∀ i j, |Q i j| ≤ L)
    (hnear : ∀ i j, |eval (front y) (P i j) - Q i j| ≤ ε)
    (hzero : read Q s J (back y) = 0) :
    |eval y (zoom P s J)| ≤ sensitivity ι κ L * ε := by
  have hx (l : Lower ι) : |back y l| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm y (Sum.inr l)).trans hy).trans hl
  have h := read_error (P := P.map (eval (front y))) J hp hs
    (hk.trans hl) hx he hP hQ hnear
  rw [hzero, sub_zero, ← eval_zoom] at h
  have e : Sum.elim (front y) (back y) = y := by funext i; cases i <;> rfl
  rwa [e] at h

end FlagRecovery.Smooth
