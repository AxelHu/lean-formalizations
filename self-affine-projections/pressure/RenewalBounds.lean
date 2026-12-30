import PathBounds
import ProductSampling

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {Ω C R : Type*} [Fintype Ω] [NormedField R]
  {P : Law Ω} {letter : Ω → ℕ → C} {L : Rates} {N n l : ℕ}
  {w : Ω → ℕ → ℕ → R}

theorem active_piece (hw : Rule L P letter w l (n+1)) (hp : Independent P letter)
    (N : ℕ) :
    l1 P (fun x => piece (w x) N l n - if n = 0 then 1 else 0) ≤
      L.ratio ^ (n+1) * (L.first * L.total ^ n) := by
  have same (x : Ω) := active_sum (N := N) (n := n) (w x) l
    (by simpa only [Nat.add_zero] using hw.base x 0 (Nat.succ_pos n))
  simp only [← same]
  refine (l1_sum P univ (fun q x => active (w x) l q)).trans ?_
  refine (sum_le_sum (fun q _ => active_mean hw hp q)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (L.marked_price_sum N n) (pow_nonneg L.ratio_pos.le _)

theorem piece_mean (hw : Rule L P letter w l (n+1)) (hp : Independent P letter)
    (N : ℕ) (hn : 0 < n) :
    l1 P (fun x => piece (w x) N l n) ≤ L.ratio * L.first * (L.ratio * L.total) ^ n := by
  have h := active_piece hw hp N
  simp only [if_neg (Nat.ne_of_gt hn), sub_zero] at h
  refine h.trans_eq ?_
  rw [mul_pow, pow_succ]
  ring

def keep (N n k : ℕ) : Finset (Paths N n) :=
  univ.filter fun q => ∑ i ∈ range n, digit q i ≤ k

def approx (N n k : ℕ) (w : ℕ → ℕ → R) (l : ℕ) :=
  ∑ q ∈ keep N n k, leaf w l 0 q

theorem keep_marks {q : Paths N n} {k : ℕ} (hq : q ∈ keep N n k) :
    (marks q n).card ≤ k := by
  rw [total_marks]
  exact (mem_filter.mp hq).2

theorem tail_mean (hw : Rule L P letter w l n) (hp : Independent P letter)
    (hn : n ≤ N) (k : ℕ) :
    l1 P (fun x => product (w x) l n - approx N n k (w x) l) ≤
      L.ratio ^ (k+1) * L.total ^ n := by
  let t := univ \ keep N n k
  have split_sum (x : Ω) : product (w x) l n - approx N n k (w x) l =
      ∑ q ∈ t, leaf (w x) l 0 q := by
    rw [← product_sum (w x) l hn, approx]
    exact (sum_sdiff_eq_sub (subset_univ _)).symm
  simp only [split_sum]
  refine (l1_sum P t (fun q x => leaf (w x) l 0 q)).trans ?_
  have each (q) (hq : q ∈ t) :
      l1 P (fun x => leaf (w x) l 0 q) ≤ L.ratio ^ (k+1) * L.price q := by
    have he := (mem_sdiff.mp hq).2
    rw [keep, mem_filter, and_iff_right (mem_univ _), not_le] at he
    exact (leaf_mean hw hp q).trans (L.tail_price k q he)
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg L.ratio_pos.le _)
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ t)
    fun q _ _ => L.price_nn q).trans (L.price_sum N n)

theorem retained_cost (L : Rates) (N n k : ℕ) :
    ∑ q ∈ keep N n k, L.cost q ≤ (1 / L.a) ^ k * L.total ^ n := by
  refine (sum_le_sum (fun q hq => L.head_price k q (mem_filter.mp hq).2)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg zero_le_one L.a_pos.le) _)
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun q _ _ => L.price_nn q).trans (L.price_sum N n)

end Scan

end FlagRecovery.Pressure
