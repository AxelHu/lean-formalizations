module

public import CommutingLifts.LieVerticesDynkin
public import Mathlib.Tactic.Ring

/-!
# Strict improvement of a weighted filling under a separating cut
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Garnir

variable {n : ℕ}

def score (v : Letter n → ℕ) (g : Sn n) : ℤ :=
  ∑ z, (v z : ℤ) * (g z).val

theorem score_mul (v : Letter n → ℕ) (g u : Sn n) :
    score v (g * u) = ∑ z, (v (u⁻¹ z) : ℤ) * (g z).val := by
  rw [← Equiv.sum_comp u (fun z => (v (u⁻¹ z) : ℤ) * (g z).val)]
  exact sum_congr rfl fun z _ => by rw [show u⁻¹ (u z) = z from u.symm_apply_apply z]; rfl

private theorem score_diff (v : Letter n → ℕ) (g u : Sn n) (b : ℤ) :
    ∑ z, ((v (u⁻¹ z) : ℤ) - v z) * (2 * (g z).val - b) =
      2 * (score v (g * u) - score v g) := by
  calc
    _ = ∑ z, (2 * ((v (u⁻¹ z) : ℤ) * (g z).val - (v z : ℤ) * (g z).val) -
        b * ((v (u⁻¹ z) : ℤ) - v z)) := sum_congr rfl fun z _ => by ring
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
        Equiv.sum_comp u⁻¹ (fun z => (v z : ℤ)), sub_self, mul_zero, sub_zero, score_mul]
      rfl

/-- A letter in a position gaining weight is above a fixed cut, and one
losing weight is below that cut. Any actual transfer then improves the score. -/
theorem score_lt (v : Letter n → ℕ) (g u : Sn n) {x y : Letter n} (hxy : g y < g x)
    (hi : ∀ z, v z < v (u⁻¹ z) → g x ≤ g z)
    (lo : ∀ z, v (u⁻¹ z) < v z → g z ≤ g y)
    (hn : ∃ z, v (u⁻¹ z) ≠ v z) : score v g < score v (g * u) := by
  let b : ℤ := (g x).val + (g y).val
  let w (z : Letter n) := ((v (u⁻¹ z) : ℤ) - v z) * (2 * (g z).val - b)
  have he (z : Letter n) (hz : v (u⁻¹ z) ≠ v z) : 0 < w z := by
    have h : (g y).val < (g x).val := hxy
    unfold w b
    rcases hz.lt_or_gt with hl | hu
    · have hv : (g z).val ≤ (g y).val := lo z hl
      exact mul_pos_of_neg_of_neg (by omega) (by omega)
    · have hv : (g x).val ≤ (g z).val := hi z hu
      exact mul_pos (by omega) (by omega)
  have ht : 0 < ∑ z, w z := by
    apply sum_pos'
    · intro z _
      by_cases hz : v (u⁻¹ z) = v z
      · simp only [w, hz, sub_self, zero_mul, le_refl]
      · exact (he z hz).le
    · obtain ⟨z, hz⟩ := hn
      exact ⟨z, mem_univ _, he z hz⟩
  unfold w at ht
  rw [score_diff] at ht
  omega

theorem swap_score_lt (v : Letter n → ℕ) (g : Sn n) {x y : Letter n}
    (hxy : g y < g x) (hv : v x < v y) : score v g < score v (g * Equiv.swap x y) := by
  apply score_lt v g _ hxy
  · intro z hz
    rw [Equiv.swap_inv, Equiv.swap_apply_def] at hz
    split_ifs at hz with hx hy
    · exact hx.symm ▸ le_rfl
    · exact False.elim (hv.not_ge (hy ▸ hz.le))
    · exact False.elim (lt_irrefl _ hz)
  · intro z hz
    rw [Equiv.swap_inv, Equiv.swap_apply_def] at hz
    split_ifs at hz with hx hy
    · exact False.elim (hv.not_ge (hx ▸ hz.le))
    · exact hy.symm ▸ le_rfl
    · exact False.elim (lt_irrefl _ hz)
  · exact ⟨x, by rw [Equiv.swap_inv, Equiv.swap_apply_left]; exact hv.ne'⟩

end Garnir

end
end CommutingLifts.LieVertices.Polytabloid
