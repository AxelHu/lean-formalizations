import BZPanel

/-! # Combining an independent product bound with a geometric density test -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

/-- Balancing the two tests costs the square root of the allowed density. -/
theorem switch_bounds {J A G H B δ τ : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (a : 0 ≤ A) (g : 0 ≤ G) (h : 0 ≤ H) (b : 0 ≤ B)
    (small : J ≤ 2*δ*G + 2*A^2)
    (large : J ≤ 2*δ*H + δ^2*(2*τ^2 + B)) :
    J ≤ 2*δ*(G + H) + 2*δ*τ*A + δ^2*B := by
  by_cases ha : A ≤ δ*τ
  · linarith [mul_le_mul_of_nonneg_right ha a, mul_nonneg hδ h,
      mul_nonneg (sq_nonneg δ) b]
  linarith [mul_le_mul_of_nonneg_left (le_of_not_ge ha)
    (mul_nonneg hδ hτ),mul_nonneg hδ g]

variable {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
variable {δ x y e : ℝ} {X Y : ι × κ → ℝ} {U : ι → ℝ} {V : κ → ℝ}

def activity {α : Type} [Fintype α] (x y : ℝ) (X Y : α → ℝ) (e : ℝ) : ℝ :=
  travel x X + travel y Y + 2*e

theorem panel {d τ B : ℝ} {D : ι × κ → ℝ}
    (hd : 0 ≤ δ) (he : 0 ≤ e) (ht : 0 ≤ τ) (hb : 0 ≤ B)
    (ux : ∀ z, X z ≤ U z.1) (vy : ∀ z, Y z ≤ V z.2)
    (u : avg U ≤ x + e) (v : avg V ≤ y + e)
    (test : avg (fun z => jump (δ/2) d (D z)) ≤ 2*τ^2 + B) :
    δ^2 * avg (fun z => jump δ x (X z)) ≤ 2*δ*(gap x y X Y + gap x d X D)
      + 2*δ*τ*activity x y X Y e + δ^2*B := by
  have ha : 0 ≤ activity x y X Y e :=
    add_nonneg (add_nonneg (avg_nn fun _ => abs_nonneg _) (avg_nn fun _ => abs_nonneg _))
      (mul_nonneg zero_le_two he)
  exact switch_bounds hd ht ha (gap_nn _ _ _ _) (gap_nn _ _ _ _) hb
    (panel_small hd he ux vy u v)
    ((panel_compare hd x d X D).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left test (sq_nonneg δ))))

end BoxRank
