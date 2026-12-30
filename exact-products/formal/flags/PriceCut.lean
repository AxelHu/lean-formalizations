import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Finite cuts in the order of weights. Ties are kept together, and neither
the threshold nor the weight vector is assumed generic.
-/

noncomputable section
namespace FlagRecovery.Price
open Finset

variable {ι : Type*} {P : Finset ι}

def cost (w : ι → ℝ) (A : Finset ι) : ℝ := ∑ i ∈ A, w i

theorem cost_mono {A B : Finset ι} {w : ι → ℝ}
    (inc : A ⊆ B) (pos : ∀ i ∈ B, 0 ≤ w i) :
    cost w A ≤ cost w B :=
  sum_le_sum_of_subset_of_nonneg inc (fun i hi _ => pos i hi)

/-- First level whose whole closed sublevel satisfies a given test. -/
theorem select_level (r : ι → ℝ) (pred : Finset ι → Prop)
    (nonempty : P.Nonempty) (last : pred P) :
    ∃ j ∈ P, pred (P.filter (fun i => r i ≤ r j)) ∧
      (P.filter (fun i => r i < r j) = ∅ ∨
        ¬ pred (P.filter (fun i => r i < r j))) := by
  classical
  let S := P.filter (fun j => pred (P.filter (fun i => r i ≤ r j)))
  have hs : S.Nonempty := by
    obtain ⟨i, hi, hmax⟩ := exists_max_image P r nonempty
    have eq : P.filter (fun j => r j ≤ r i) = P := filter_true_of_mem hmax
    exact ⟨i, mem_filter.mpr ⟨hi, by rw [eq]; exact last⟩⟩
  obtain ⟨j, hj, hmin⟩ := exists_min_image S r hs
  obtain ⟨jp, test⟩ := mem_filter.mp hj
  refine ⟨j, jp, test, ?_⟩
  let B := P.filter (fun i => r i < r j)
  by_cases hb : B = ∅
  · exact Or.inl hb
  right
  intro good
  obtain ⟨k, hk, mk⟩ := exists_max_image B r (nonempty_iff_ne_empty.mpr hb)
  obtain ⟨kp, kl⟩ := mem_filter.mp hk
  have eq : P.filter (fun i => r i ≤ r k) = B := by
    ext i
    constructor
    · intro hi
      obtain ⟨ip, ile⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨ip, lt_of_le_of_lt ile kl⟩
    · intro hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, mk i hi⟩
  have ks : k ∈ S := mem_filter.mpr ⟨kp, by rw [eq]; exact good⟩
  exact (not_le.mpr kl) (hmin k ks)

variable [DecidableEq ι] {R : Finset ι} {w : ι → ℝ} {s : ℝ}

/-- A cut between the outside-only and the full-rectangle costs. -/
theorem pivot (inc : R ⊆ P) (hr : R.Nonempty) (pos : ∀ i ∈ P, 0 < w i)
    (sp : 0 < s) (loss : s < cost w P) :
    ∃ b : ℝ, 0 < b ∧ cost w ((P.filter (fun i => w i < b)) \ R) < s ∧
      s < cost w (R ∪ P.filter (fun i => w i ≤ b)) := by
  have nonempty := hr.mono inc
  have rwpos : 0 < cost w R := sum_pos (fun i hi => pos i (inc hi)) hr
  obtain ⟨j, hj, above, before⟩ := select_level (P := P) w
    (fun A => s < cost w (R ∪ A)) nonempty (by simpa [union_eq_right.mpr inc])
  refine ⟨w j, pos j hj, ?_, above⟩
  rcases before with h | h
  · simpa [h, cost] using sp
  have small := le_of_not_gt h
  let B := P.filter (fun i => w i < w j)
  have eq : cost w (B \ R) + cost w R = cost w (R ∪ B) := by
    have t : R ⊆ R ∪ B := subset_union_left
    have diff : (R ∪ B) \ R = B \ R := by
      ext i
      simp
      tauto
    rw [← diff]
    exact sum_sdiff t
  change cost w (R ∪ B) ≤ s at small
  change cost w (B \ R) < s
  linarith only [eq, small, rwpos]

/-- Choose a positive relative resolution in the required interval while
avoiding every ratio of an inside weight and an outside weight. -/
theorem choose_price {a b : ι} (ha : a ∈ R) (order : w a < w b)
    (inc : R ⊆ P) (pos : ∀ i ∈ P, 0 < w i) (sp : 0 < s) (loss : s < cost w P) :
    ∃ x u : ℝ, 0 < x ∧ 0 < u ∧ w a < u*x ∧ u*x < w b ∧
      cost w ((P.filter (fun i => w i < u)) \ R) < s ∧
      s < cost w (R ∪ P.filter (fun i => w i ≤ u)) ∧
      ∀ i ∈ R, ∀ j ∈ P \ R, x ≠ w i / w j := by
  obtain ⟨u, up, lo, hi⟩ := pivot inc ⟨a, ha⟩ pos sp loss
  let ratios := (R ×ˢ (P \ R)).image (fun e => w e.1 / w e.2)
  have lt : w a / u < w b / u := (div_lt_div_iff_of_pos_right up).mpr order
  obtain ⟨x, ⟨xl, xu⟩, ok⟩ := (Set.Ioo_infinite lt).exists_notMem_finset ratios
  have xp := lt_trans (div_pos (pos a (inc ha)) up) xl
  refine ⟨x, u, xp, up, ?_, ?_, lo, hi, ?_⟩
  · rw [mul_comm]
    exact (div_lt_iff₀ up).mp xl
  · rw [mul_comm]
    exact (lt_div_iff₀ up).mp xu
  · intro i hi j hj he
    apply ok
    exact mem_image.mpr ⟨(i,j), mem_product.mpr ⟨hi,hj⟩, he.symm⟩

end FlagRecovery.Price
