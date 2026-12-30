import BlockEntropy

/-!
Two arrays of visible records. All the coarse labels are kept
in the key. Conditioning the tested array on the complete other
array is essential to the direction of the inequality.
-/

noncomputable section
namespace FlagRecovery.Clock
open PadicOverlap PadicOverlap.Law DiagonalDimension DiagonalOverlap Finset
open scoped Classical

variable {Ω K X Y : Type*} [Fintype Ω] (μ : Law Ω) (key : Ω → K)

theorem both_fine (x : Ω → X) (y : Ω → Y) :
    CE μ (finer key y) x + CE μ (finer key x) y ≤ CE μ key (finer x y) := by
  rw [CE_chain]
  exact add_le_add (CE_condition μ key y x) le_rfl

theorem choose (x : Ω → X) (y : Ω → Y) {a b : ℝ}
    (deficit : CE μ key (finer x y) ≤ a+b) :
    CE μ (finer key y) x ≤ a ∨ CE μ (finer key x) y ≤ b := by
  by_contra! no
  exact (not_lt_of_ge ((both_fine μ key x y).trans deficit)) (add_lt_add no.1 no.2)

open Block

theorem short (x : ℕ → Ω → X) {N : ℕ} (pos : 0 < N) {a : ℝ}
    (gap : CE μ key (records x N) ≤ N*a) :
    ∃ i ∈ range N, CE μ (finer key (records x i)) (x i) ≤ a := by
  by_contra! no
  rw [list_chain] at gap
  have bad := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr pos.ne') no
  rw [sum_const,card_range,nsmul_eq_mul] at bad
  exact gap.not_gt bad

/-- Test on a shorter interval while keeping the other fine label
unchanged. Records can include redundant coarser labels. -/
theorem choose_interval (x : ℕ → Ω → X) (y : ℕ → Ω → Y)
    {N : ℕ} (pos : 0 < N) {a b : ℝ}
    (gap : CE μ key (finer (records x N) (records y N)) ≤ N*(a+b)) :
    (∃ i ∈ range N, CE μ (finer (finer key (records y N)) (records x i)) (x i) ≤ a) ∨
    (∃ i ∈ range N, CE μ (finer (finer key (records x N)) (records y i)) (y i) ≤ b) := by
  rw [mul_add] at gap
  exact (choose μ key _ _ gap).imp (short μ _ x pos) (short μ _ y pos)

end FlagRecovery.Clock
