import RenewalBounds
import RenewalCut

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {Ω C R : Type*} [Fintype Ω] [NormedField R]
  {P : Law Ω} {letter : Ω → ℕ → C} {L : Rates} {N n l : ℕ}
  {w : Ω → ℕ → ℕ → R}

section
variable (hw : Rule L P letter w l n)
include hw

theorem block_leaf (q : Paths N n) :
    Reads letter (range n) (fun x => leaf (w x) l 0 q) := by
  intro x y he
  by_cases ht : depth q 0 n = 0
  · exact leaf_reads hw q x y (fun i hi => he i (within q ht hi))
  simp [leaf, ht]

theorem block_product (hn : n ≤ N) :
    Reads letter (range n) (fun x => product (w x) l n) := by
  intro x y hxy
  dsimp only
  rw [← product_sum (w x) l hn, ← product_sum (w y) l hn]
  exact sum_congr rfl (fun q _ => block_leaf hw q x y hxy)

end

theorem block_piece (hw : Rule L P letter w l (n+1)) (N : ℕ) :
    Reads letter (range (n+1)) (fun x => piece (w x) N l n) := by
  intro x y hxy
  dsimp only
  rw [← segment_sum (w x) l, ← segment_sum (w y) l]
  apply sum_congr rfl
  intro q _
  unfold segment
  exact if_congr Iff.rfl (block_leaf hw q x y hxy) rfl

theorem product_bound (hw : Rule L P letter w l n) (x : Ω) :
    ‖product (w x) l n‖ ≤ L.H ^ n := by
  suffices ∀ m ≤ n, ‖product (w x) l m‖ ≤ L.H ^ m from this n le_rfl
  intro m
  induction m with
  | zero => simp [product]
  | succ m ih =>
    intro hm
    have h := hw.sup x (n-1-m) (m+1) (by omega) (by omega)
    rw [show n - 1 - (n - 1 - m) = m by omega] at h
    rw [product, norm_mul, pow_succ']
    exact mul_le_mul h (ih (by omega)) (norm_nonneg _) L.H_pos.le

end Scan

end FlagRecovery.Pressure
