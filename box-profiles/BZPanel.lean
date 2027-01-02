import BZJumps

/-! # Independence and two directional upper bounds -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
variable {δ x y e : ℝ} {X Y : ι × κ → ℝ} {U : ι → ℝ} {V : κ → ℝ}

def gap {α : Type} [Fintype α] (x y : ℝ) (X Y : α → ℝ) : ℝ :=
  |x-y| + avg (fun i => |X i-Y i|)

theorem gap_nn {α : Type} [Fintype α] (x y : ℝ) (X Y : α → ℝ) :
    0 ≤ gap x y X Y :=
  add_nonneg (abs_nonneg _) (avg_nn fun _ => abs_nonneg _)

theorem panel_independent (hd : 0 ≤ δ) (ux : ∀ z, X z ≤ U z.1)
    (vy : ∀ z, Y z ≤ V z.2) :
    δ^2 * avg (fun z => jump δ x (X z)) ≤ 2*δ * gap x y X Y +
      2 * (avg (fun i => height x (U i)) * avg (fun j => height y (V j))) := by
  have h := avg_mono fun z => jump_axes (x := x) (y := y) hd (ux z) (vy z)
  rw [avg_scale,avg_add,avg_scale,avg_add,avg_const,avg_scale] at h
  rw [avg_sep (fun i => height x (U i)) (fun j => height y (V j))] at h
  exact h

theorem panel_small (hd : 0 ≤ δ) (he : 0 ≤ e)
    (ux : ∀ z, X z ≤ U z.1) (vy : ∀ z, Y z ≤ V z.2)
    (u : avg U ≤ x + e) (v : avg V ≤ y + e) :
    δ^2 * avg (fun z => jump δ x (X z)) ≤ 2*δ * gap x y X Y +
      2 * (travel x X + travel y Y + 2*e)^2 := by
  have a := avg_height ux (by rw [avg_fst U]; exact u : avg (fun z : ι × κ => U z.1) ≤ x+e)
  have b := avg_height vy (by rw [avg_snd V]; exact v : avg (fun z : ι × κ => V z.2) ≤ y+e)
  rw [avg_fst (fun i => height x (U i))] at a
  rw [avg_snd (fun j => height y (V j))] at b
  have hX : 0 ≤ travel x X := avg_nn fun _ => abs_nonneg _
  have hY : 0 ≤ travel y Y := avg_nn fun _ => abs_nonneg _
  refine (panel_independent (x := x) (y := y) hd ux vy).trans ?_
  apply add_le_add le_rfl
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (a.trans (by linarith))
    (b.trans (by linarith)) (avg_nn fun _ => height_nn _ _) (by linarith)) zero_le_two

theorem panel_compare {α : Type} [Fintype α] [Nonempty α] (hd : 0 ≤ δ)
    (x d : ℝ) (X D : α → ℝ) :
    δ^2 * avg (fun z => jump δ x (X z)) ≤ 2*δ * gap x d X D +
      δ^2 * avg (fun z => jump (δ/2) d (D z)) := by
  have h := avg_mono fun z => jump_compare hd x (X z) d (D z)
  rw [avg_scale,avg_add,avg_scale,avg_add,avg_const,avg_scale] at h
  exact h

end BoxRank
