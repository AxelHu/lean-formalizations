import BZBlock
import Mathlib.Data.Fintype.Prod

/-! # Averages on a product of finite grids -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem avg_split (f : ι × κ → ℝ) :
    avg f = avg (fun i => avg (fun j => f (i,j))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [← sum_div,div_div]
  ring

theorem avg_sep (u : ι → ℝ) (v : κ → ℝ) :
    avg (fun z : ι × κ => u z.1 * v z.2) = avg u * avg v := by
  rw [avg_split]
  simp only [avg_scale]
  unfold avg
  rw [← sum_mul]
  ring

theorem avg_fst [Nonempty κ] (u : ι → ℝ) :
    avg (fun z : ι × κ => u z.1) = avg u := by
  rw [avg_split]
  simp

theorem avg_snd [Nonempty ι] (v : κ → ℝ) :
    avg (fun z : ι × κ => v z.2) = avg v := by
  rw [avg_split]
  simp

theorem avg_height [Nonempty ι] {x e : ℝ} {f u : ι → ℝ} (h : ∀ i, f i ≤ u i)
    (hu : avg u ≤ x + e) : avg (fun i => height x (u i)) ≤ travel x f + e := by
  have point (i : ι) : height x (u i) ≤ |f i-x| + (u i-x) := by
    exact max_le (le_add_of_nonneg_left (abs_nonneg _)) (by linarith [h i,neg_le_abs (f i-x)])
  have hm := avg_mono point
  have he : avg (fun i => u i - x) = avg u - x := by
    rw [avg_sub,avg_const]
  rw [avg_add,he] at hm
  unfold travel
  linarith

end BoxRank
