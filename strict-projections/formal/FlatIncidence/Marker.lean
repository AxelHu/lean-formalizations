import FlatIncidence.Schubert
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-! Available digits with arbitrary later tails, and the lexicographic gap estimate. -/

noncomputable section

namespace FlatIncidence

namespace Marker

open Finset

/-- Index digits in increasing order of the tested scalar reading. -/
def blocked (d : ℕ) (t c : ℝ) (j : ℕ) : Prop :=
  ∃ m : ℤ, |t + (j : ℝ) * c - m| ≤ (d + 1 : ℝ) * c

theorem width {b d x y : ℕ} {t c : ℝ} (hc : 0 < c)
    (short : ((b : ℝ) + 2 * d + 2) * c < 1)
    (hx : x < b) (hy : y < b)
    (bx : blocked d t c x) (by' : blocked d t c y) :
    y ≤ x + 2 * d + 2 := by
  obtain ⟨m, hm⟩ := bx
  obtain ⟨n, hn⟩ := by'
  obtain ⟨mlo, mhi⟩ := abs_le.mp hm
  obtain ⟨nlo, nhi⟩ := abs_le.mp hn
  have hx' := mul_lt_mul_of_pos_right (show (x : ℝ) < b by exact_mod_cast hx) hc
  have hy' := mul_lt_mul_of_pos_right (show (y : ℝ) < b by exact_mod_cast hy) hc
  have x0 : 0 ≤ (x : ℝ) * c := mul_nonneg (Nat.cast_nonneg _) hc.le
  have y0 : 0 ≤ (y : ℝ) * c := mul_nonneg (Nat.cast_nonneg _) hc.le
  have eq : m = n := by
    rcases lt_trichotomy m n with lt | eq | gt
    · have h : (m : ℝ) + 1 ≤ n := by exact_mod_cast (Int.add_one_le_iff.mpr lt)
      linarith
    · exact eq
    · have h : (n : ℝ) + 1 ≤ m := by exact_mod_cast (Int.add_one_le_iff.mpr gt)
      linarith
  subst n
  have h : (y : ℝ) ≤ x + 2 * (d : ℝ) + 2 := by
    apply le_of_mul_le_mul_right _ hc
    linarith
  exact_mod_cast h

theorem available {b d : ℕ} {t c : ℝ} (hc : 0 < c)
    (short : ((b : ℝ) + 2 * d + 2) * c < 1) :
    ∃ S : Finset ℕ, S ⊆ range b ∧ b ≤ S.card + 2 * d + 3 ∧
      ∀ j ∈ S, ∀ e : ℝ, |e| ≤ d * c → ∀ n : ℤ,
        c < |t + (j : ℝ) * c + e - n| := by
  classical
  let A := (range b).filter (blocked d t c)
  let S := (range b).filter fun j => ¬ blocked d t c j
  have bound : A.card ≤ 2 * d + 3 := by
    by_cases empty : A.Nonempty
    · let m := A.min' empty
      have hm : m ∈ range b ∧ blocked d t c m := mem_filter.mp (A.min'_mem empty)
      have sub : A ⊆ Icc m (m + 2 * d + 2) := by
        intro y hy
        have h := mem_filter.mp hy
        refine mem_Icc.mpr ⟨A.min'_le _ hy, ?_⟩
        exact width hc short (mem_range.mp hm.1) (mem_range.mp h.1) hm.2 h.2
      have h := card_le_card sub
      rw [Nat.card_Icc] at h
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp empty]
  have split : A.card + S.card = b :=
    (card_filter_add_card_filter_not (s := range b) (blocked d t c)).trans (card_range b)
  refine ⟨S, filter_subset _ _, by omega, ?_⟩
  intro j hj e he n
  have away := (mem_filter.mp hj).2
  by_contra! h
  apply away
  refine ⟨n, ?_⟩
  have h₁ := abs_sub_le (t + (j : ℝ) * c) (t + (j : ℝ) * c + e) n
  rw [show (t + (j : ℝ) * c) - (t + (j : ℝ) * c + e) = -e by ring, abs_neg] at h₁
  linarith

/-- A difference resolved at the first distinct scalar reading cannot be
destroyed by all later readings together, including a quadratic remainder. -/
theorem first_gap {x y w e δ : ℝ} (hw : 0 < w)
    (hxy : δ ≤ |x - y|) (tail : 2 * |e| ≤ w * δ) :
    w * |x - y| ≤ 2 * |w * (x - y) + e| ∧
    2 * |w * (x - y) + e| ≤ 3 * (w * |x - y|) := by
  have h := abs_abs_sub_abs_le (w * (x - y) + e) (w * (x - y))
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hw] at h
  have h' := mul_le_mul_of_nonneg_left hxy hw.le
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor <;> linarith

end Marker

end FlatIncidence
