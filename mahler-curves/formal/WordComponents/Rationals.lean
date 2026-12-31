import WordComponents.Evaluation
import MahlerCurves.Primitive

/-! Rational points of arbitrarily large reduced denominator in every
open interval. Their Mahler measure is bounded below by that denominator. -/

noncomputable section
namespace WordComponents
open Polynomial
open scoped Polynomial

theorem denominator_separation {r s : ℚ} (h : (r:ℝ) < (s:ℝ)) :
    1 ≤ ((s:ℝ) - r) * ((r.den:ℝ)*s.den) := by
  have hr : (0:ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  have hs : (0:ℝ) < s.den := Nat.cast_pos.mpr s.den_pos
  let k : ℤ := s.num*r.den-r.num*s.den
  have he : ((s:ℝ) - r) * ((r.den:ℝ)*s.den) = (k:ℝ) := by
    rw [Rat.cast_def,Rat.cast_def]
    unfold k
    push_cast
    field_simp
  have hh := mul_pos (sub_pos.mpr h) (mul_pos hr hs)
  rw [he] at hh ⊢
  have ht : (0:ℤ) < k := by exact_mod_cast hh
  exact_mod_cast (by omega : (1:ℤ) ≤ k)

theorem dense_rational {l r : ℝ} (h : l < r) (m : ℕ) :
    ∃ s : ℚ, (s:ℝ) ∈ Set.Ioo l r ∧ m < s.den := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  let D := (q.den : ℝ)*(m+1:ℝ)
  have hp : 0 < D := mul_pos (Nat.cast_pos.mpr q.den_pos) (by positivity)
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (lt_min hq' (lt_add_of_pos_right (q:ℝ)
    (one_div_pos.mpr hp)))
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hs'
  refine ⟨s,⟨hq.trans hs,hu⟩,?_⟩
  by_contra! hsm
  have hd : (q.den:ℝ)*s.den ≤ D :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (show s.den ≤ m+1 by omega))
      (Nat.cast_nonneg _)
  have hj : ((s:ℝ) - q) * D < 1 := (lt_div_iff₀ hp).mp (by linarith)
  exact hj.not_ge ((denominator_separation hs).trans
    (mul_le_mul_of_nonneg_left hd (sub_pos.mpr hs).le))

open MahlerCurves in
theorem den_le_measure (r : ℚ) (ha : IsAlgebraic ℚ (r:ℝ)) :
    (r.den:ℝ) ≤ measure (primitive r) := by
  obtain ⟨hu,hv⟩ := primitive_spec ha
  have h : val (primitive r) (r:ℝ) = 0 := by
    rw [eval_integer,aeval_map_algebraMap] at hv
    exact hv
  have he := large_den h hu.nonzero
  apply le_trans _ (leading_coeff_le_mahlerMeasure _)
  rw [leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective,real_leading]
  simpa using (show (r.den:ℝ) ≤ |((primitive r).leadingCoeff:ℝ)| by
    exact_mod_cast (show (r.den:ℤ) ≤ |(primitive r).leadingCoeff| by
        rw [← Int.natCast_natAbs]
        exact_mod_cast he))

end WordComponents
