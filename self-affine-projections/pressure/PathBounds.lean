import WindowRules
import PriceSum
import ActiveSegment

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {Ω C R : Type*} [Fintype Ω] [NormedField R]
  {P : Law Ω} {letter : Ω → ℕ → C} {L : Rates} {N n l : ℕ}
  {w : Ω → ℕ → ℕ → R}

variable (hw : Rule L P letter w l n)
include hw

theorem leaf_reads (q : Paths N n) :
    Reads letter (marks q n) (fun x => leaf (w x) l 0 q) := by
  intro x y he
  unfold leaf
  split
  · rename_i ht
    exact prod_congr rfl fun i hi =>
      factor_reads hw q (mem_range.mp hi) ht x y
        (fun j hj => he j (window_marked q (mem_range.mp hi) hj))
  rfl

theorem leaf_sup (q : Paths N n) (x : Ω) :
    ‖leaf (w x) l 0 q‖ ≤ L.cost q := by
  unfold leaf
  split
  · rename_i ht
    rw [raw, norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _)
      fun i hi => factor_sup hw q (mem_range.mp hi) ht x
  rw [norm_zero]
  exact L.cost_nn q

theorem leaf_mean (hp : Independent P letter) (q : Paths N n) :
    l1 P (fun x => leaf (w x) l 0 q) ≤
      L.cost q * L.r ^ (∑ i ∈ range n, digit q i) := by
  by_cases ht : depth q 0 n = 0
  · obtain ⟨t, sub, dis, count⟩ := paid q n
    have hs : t ⊆ range n := sub.trans (filter_subset _ _)
    have h := selected_product hp (range n) t (window q) (factor w l q)
      (fun i => L.charge (digit q i)) (fun i => 3 * width q i) L.r hs dis
      (fun i hi => factor_reads hw q (mem_range.mp (hs hi)) ht)
      (fun _ _ => L.charge_nn _)
      (fun i hi => factor_sup hw q (mem_range.mp hi) ht)
      (fun i hi => factor_mean hw q (sub hi) ht)
    simp only [leaf, ht, if_pos]
    rw [← mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one L.decay.le L.r_lt.le count) (L.cost_nn q))
  apply l1_le
  intro x
  rw [leaf, if_neg ht, norm_zero]
  exact mul_nonneg (L.cost_nn _) (pow_nonneg L.decay.le _)

theorem active_mean (hp : Independent P letter) (q : Paths N n) :
    l1 P (fun x => active (w x) l q) ≤
      L.ratio ^ n * if 0 < digit q 0 then L.price q else 0 := by
  by_cases h : ∃ y, active (w y) l q ≠ 0
  · obtain ⟨y, hy⟩ := h
    obtain ⟨hd, eq, _⟩ := active_rule _ _ _ hy
    have hleaf : ∀ x, active (w x) l q = leaf (w x) l 0 q := by
      unfold active segment at *
      split
      · split
        · intro
          rfl
        simp_all
      simp_all
    have hmean := leaf_mean hw hp q
    rw [L.price_identity, eq] at hmean
    simp only [hleaf, if_pos hd]
    exact hmean
  push Not at h
  apply l1_le
  intro x
  rw [h x, norm_zero]
  apply mul_nonneg (pow_nonneg L.ratio_pos.le _)
  split
  · exact L.price_nn _
  exact le_rfl

end Scan

end FlagRecovery.Pressure
