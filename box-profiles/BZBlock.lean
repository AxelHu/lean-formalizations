import BZLeaf

/-! # High terminal values are controlled by positive jumps and total travel -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

namespace Tree

variable {ι : Type} [Fintype ι] [Nonempty ι] (T : Tree ι)

omit [Nonempty ι] in
theorem cost_nn {g : ℝ → (ι → ℝ) → ℝ} (h : ∀ x f, 0 ≤ g x f) :
    0 ≤ T.cost g := by
  induction T with
  | tip => exact le_rfl
  | fork x kids ih => exact add_nonneg (h _ _) (avg_nn ih)

omit [Nonempty ι] in
theorem travel_nn : 0 ≤ T.cost travel := T.cost_nn fun _ _ => avg_nn fun _ => abs_nonneg _

omit [Nonempty ι] in
theorem loss_nn : 0 ≤ T.cost loss := T.cost_nn fun _ _ => le_max_right _ _

/-- Ordered as on paper, with m denoting the number of geometric cutoffs.
The number of levels of the tree can be arbitrary. -/
theorem block {c δ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ δ) (m : ℕ)
    (hx : T.start ≤ 1) (hz : T.onLeaves fun z => z ≤ 1) :
    m * (T.readout (shoulder c) - shoulder c T.start) ≤
      m * T.readout (jump δ T.start) + 2*m*T.cost loss +
      (m*cut δ m + 4*(Fintype.card ι:ℝ) + 2) * T.cost travel := by
  have h := T.readout_mono (T.onLeaves_imp hz (fun z h => shoulder_leaf hc hx h hd m))
  rw [readout_scale,readout_sub,readout_const,readout_add,readout_add,
    readout_scale,readout_sub,readout_const,readout_scale,readout_scale] at h
  have h1 := mul_le_mul_of_nonneg_left (T.recover hd m)
    (mul_nonneg zero_le_two (height_nn c T.start))
  have h2 := mul_le_mul_of_nonneg_right (height_top hc hx)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) T.loss_nn)
      (mul_nonneg (by positivity : 0 ≤ 2 * (Fintype.card ι:ℝ)) T.travel_nn))
  have h3 := mul_le_mul_of_nonneg_left T.final_travel
    (add_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (cut_nonneg hd m)) zero_le_two)
  linarith

end Tree

end BoxRank
