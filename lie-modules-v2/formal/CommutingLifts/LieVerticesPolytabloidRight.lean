module

public import CommutingLifts.LieVerticesPolytabloidRowSym
public import CommutingLifts.LieVerticesPolytabloidSpecht

/-!
# Right row symmetry in the tabloid pairing
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n)

theorem tab_eq_rows (a b : Sn n) : t.tab a = t.tab b ↔
    ∀ x, t.row (a⁻¹ x) = t.row (b⁻¹ x) := by
  rw [t.tab_eq]
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := b.surjective x
    rw [show b⁻¹ (b y) = y from b.symm_apply_apply y]
    exact h y
  · intro h y
    have hy := h (b y)
    rw [show b⁻¹ (b y) = y from b.symm_apply_apply y] at hy
    exact hy

variable {w : ℕ}

theorem rowSym_right (a b : Sn n) {q : t.colGroup} (hq : q ∈ (t.rowSym w).range) :
    t.tab (a * q.val) = t.tab (b * q.val) ↔ t.tab a = t.tab b := by
  obtain ⟨s, rfl⟩ := MonoidHom.mem_range.mp hq
  have hi : (t.rowSym w s).val⁻¹ = t.permuteRows s⁻¹ := by
    rw [← Subgroup.coe_inv, ← map_inv]
    rfl
  rw [t.tab_eq_rows, t.tab_eq_rows]
  apply forall_congr'
  intro x
  rw [mul_inv_rev, mul_inv_rev, hi, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    t.permute_row, t.permute_row]
  exact (Equiv.Perm.ofSubtype s⁻¹).injective.eq_iff

variable (K : Type) [Field K]

def term (g : Sn n) (c : t.colGroup) : K :=
  eps K c.val * t.coords K (t.orbit K g).val (t.tab c.val)

theorem term_sum (g : Sn n) :
    t.pair (t.poly K) (t.orbit K g).val = ∑ c : t.colGroup, t.term K g c := by
  rw [pair, t.poly_eq, map_sum, sum_dotProduct]
  simp only [map_smul, smul_dotProduct, t.coords_delta, single_dotProduct, one_mul,
    smul_eq_mul, term]

/-- Right multiplication by a row symmetry contributes the same sign twice. -/
theorem term_right (g : Sn n) (c q : t.colGroup) (hq : q ∈ (t.rowSym w).range) :
    t.term K g (c * q) = t.term K g c := by
  unfold term
  rw [t.orbit_entry, t.orbit_entry, mul_sum, mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.mulRight q)
  intro d
  change _ = eps K (c * q).val *
    (if t.tab (c * q).val = t.tab (g * (d * q).val) then eps K (d * q).val else 0)
  simp only [Subgroup.coe_mul, ← mul_assoc, t.rowSym_right _ _ hq, eps_mul]
  split
  · rw [mul_assoc, ← mul_assoc (eps K q.val), mul_comm (eps K q.val), mul_assoc,
      eps_sq, mul_one]
  · simp

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
