module

public import CommutingLifts.LieVerticesPolytabloidRanks

/-!
# The signed column stabilizer of each relabelled filling
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n)

/-- Relabel every box by `g`. The new letter `x` occupies the old box of `g⁻¹ x`. -/
def relabel (g : Sn n) : Tableau n where
  rows := t.rows
  width := t.width
  boxes := g.symm.trans t.boxes

theorem relabel_col (g : Sn n) (x : Letter n) :
    (t.relabel g).col x = t.col (g⁻¹ x) := rfl

theorem relabel_colGroup (g d : Sn n) :
    d ∈ (t.relabel g).colGroup ↔ g⁻¹ * d * g ∈ t.colGroup := by
  constructor
  · intro hd x
    have h := hd (g x)
    rw [t.relabel_col, t.relabel_col, show g⁻¹ (g x) = x from g.symm_apply_apply x] at h
    exact h
  · intro hc x
    obtain ⟨y, rfl⟩ := g.surjective x
    rw [t.relabel_col, t.relabel_col, show g⁻¹ (g y) = y from g.symm_apply_apply y]
    exact hc y

def colConj (g : Sn n) : t.colGroup ≃ (t.relabel g).colGroup where
  toFun c := ⟨MulAut.conj g c.val, by
    rw [t.relabel_colGroup, ← MulAut.conj_symm_apply, MulEquiv.symm_apply_apply]
    exact c.property⟩
  invFun d := ⟨(MulAut.conj g).symm d.val, (t.relabel_colGroup g _).mp d.property⟩
  left_inv c := Subtype.ext (MulEquiv.symm_apply_apply _ _)
  right_inv d := Subtype.ext (MulEquiv.apply_symm_apply _ _)

variable (K : Type) [Field K]

theorem eps_conj (g d : Sn n) : eps K (g * d * g⁻¹) = eps K d := by
  rw [eps_mul, eps_mul, eps_inv, mul_comm (eps K g), mul_assoc, eps_sq, mul_one]

theorem signed_column (g : Sn n) :
    (t.orbit K g).val =
      ∑ d : (t.relabel g).colGroup, eps K d.val • t.delta K (d.val • t.tab g) := by
  rw [t.orbit_eq]
  apply Fintype.sum_equiv (t.colConj g)
  intro c
  change _ = eps K (g * c.val * g⁻¹) • t.delta K ((g * c.val * g⁻¹) • t.tab g)
  rw [eps_conj, t.smul_tab, inv_mul_cancel_right]

theorem signed_entry {I : Type} (f : I → Sn n) (a : t.Tabloid) (i : I) :
    t.B K f a i = ∑ d : (t.relabel (f i)).colGroup,
      if a = d.val • t.tab (f i) then eps K d.val else 0 := by
  change t.coords K (t.orbit K (f i)).val a = _
  rw [t.signed_column, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun d _ => ?_
  rw [map_smul, Pi.smul_apply, t.coords_delta, Pi.single_apply]
  simp [mul_ite]

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
