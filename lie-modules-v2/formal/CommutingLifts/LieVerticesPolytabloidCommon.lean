module

public import CommutingLifts.LieVerticesPolytabloidRigid
public import CommutingLifts.LieVerticesPolytabloidRadical

/-!
# An explicit off-diagonal entry of the Gram matrix
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n)

theorem col_injective : Function.Injective (fun c : t.colGroup => t.tab c.val) := by
  intro c d h
  have h' := t.row_col_eq_one ((t.tab_eq _ _).mp h)
    (t.colGroup.mul_mem (t.colGroup.inv_mem c.property) d.property)
  exact Subtype.ext (inv_mul_eq_one.mp h')

theorem common_witness (c : t.colGroup) (hc : c ∈ t.equalGroup) :
    ∃ d : t.colGroup, d.val = t.reverse * c.val * t.reverse ∧
      t.tab c.val = t.tab (t.reverse * d.val) := by
  have hd : t.reverse * c.val * t.reverse ∈ t.colGroup := by
    intro x
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, t.col_reverse (c.val _),
      (t.mem_equalGroup c).mp hc, c.property, ← t.col_reverse, t.reverse_reverse]
  refine ⟨⟨_, hd⟩, rfl, ?_⟩
  change t.tab c.val = t.tab (t.reverse * (t.reverse * c.val * t.reverse))
  rw [← mul_assoc, ← mul_assoc, t.reverse_mul, one_mul]
  exact (QuotientGroup.mk_mul_of_mem _ t.reverse_mem).symm

variable (K : Type) [Field K]

theorem reverse_entry (c : t.colGroup) :
    t.coords K (t.orbit K t.reverse).val (t.tab c.val) =
      if c ∈ t.equalGroup then eps K c.val else 0 := by
  rw [t.orbit_entry]
  by_cases hc : c ∈ t.equalGroup
  · obtain ⟨d, hd, he⟩ := t.common_witness c hc
    rw [ite_eq_left hc, sum_eq_single d]
    · rw [ite_eq_left he]
      rw [hd, eps_mul, eps_mul, mul_comm (eps K t.reverse), mul_assoc, eps_sq, mul_one]
    · intro e _ hne
      apply ite_eq_right
      intro h
      apply hne
      apply t.col_injective
      apply (MulAction.toPerm t.reverse).injective
      exact h.symm.trans he
    · exact fun h => False.elim (h (mem_univ _))
  · rw [ite_eq_right hc]
    exact sum_eq_zero fun d _ => ite_eq_right fun h => hc (t.common_equal c d h.symm)

/-- Both signs agree on the common tabloids. Their contribution is the
order of the subgroup preserving row lengths within each column. -/
theorem reverse_pair :
    t.pair (t.poly K) (t.orbit K t.reverse).val = (Fintype.card t.equalGroup : K) := by
  rw [pair, t.poly_eq, map_sum, sum_dotProduct]
  simp only [map_smul, smul_dotProduct, t.coords_delta, single_dotProduct,
    one_mul, t.reverse_entry, smul_eq_mul, mul_ite, eps_sq, mul_zero]
  rw [sum_boole]
  exact congrArg (Nat.cast : ℕ → K) (Fintype.card_subtype (fun c => c ∈ t.equalGroup)).symm

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
