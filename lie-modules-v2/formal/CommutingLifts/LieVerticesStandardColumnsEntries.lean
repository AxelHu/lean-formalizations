module

public import CommutingLifts.LieVerticesStandardColumnsCosets

/-!
# Cancellations among signed polytabloid entries over the integers
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n)

def signZ (s : Sn n) : ℤ := Equiv.Perm.sign s

theorem signZ_mul (s u : Sn n) : signZ (s * u) = signZ s * signZ u := by
  simp [signZ]

/-- The sign belongs to the position permutation, before relabelling by `g`. -/
def garnirEntry (g : Sn n) (a : t.Tabloid) (s : Sn n) : ℤ :=
  signZ s * t.integralB id a (g * s)

theorem garnirEntry_eq (g : Sn n) (a : t.Tabloid) (s : Sn n) :
    t.garnirEntry g a s =
      ∑ c : t.colGroup, if a = t.tab (g * (s * c.val)) then signZ (s * c.val) else 0 := by
  simp only [garnirEntry, integralB, Matrix.of_apply, id, mul_sum, mul_ite, mul_zero,
    mul_assoc, signZ, Equiv.Perm.sign_mul, Units.val_mul]

theorem garnirEntry_right (g : Sn n) (a : t.Tabloid) (s u : Sn n) (hu : u ∈ t.colGroup) :
    t.garnirEntry g a (s * u) = t.garnirEntry g a s := by
  rw [t.garnirEntry_eq, t.garnirEntry_eq]
  apply Fintype.sum_equiv (Equiv.mulLeft (⟨u, hu⟩ : t.colGroup))
  intro c
  rw [mul_assoc s u]
  rfl

/-- Every column translate of the base tabloid is fixed by an odd involution
of the subgroup acting on the selected positions. -/
def Cancels (P : Subgroup (Sn n)) : Prop :=
  ∀ c : t.colGroup, ∃ q : P, q ≠ 1 ∧ q * q = 1 ∧
    Equiv.Perm.sign q.val = -1 ∧ q.val • t.tab c.val = t.tab c.val

theorem garnirEntry_total {P : Subgroup (Sn n)} (h : t.Cancels P)
    (g : Sn n) (a : t.Tabloid) : ∑ s : P, t.garnirEntry g a s.val = 0 := by
  simp only [t.garnirEntry_eq]
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro c _
  obtain ⟨q, hn, hs, he, hf⟩ := h c
  have hq : signZ q.val = -1 := by simp [signZ, he]
  apply sum_involution (fun s _ => s * q)
  · intro s _
    have ht : t.tab (g * ((s * q).val * c.val)) = t.tab (g * (s.val * c.val)) := by
      rw [Subgroup.coe_mul, mul_assoc s.val q.val, ← t.smul_tab, ← t.smul_tab,
        ← t.smul_tab q.val, hf, t.smul_tab, t.smul_tab]
    rw [ht]
    simp only [Subgroup.coe_mul, signZ_mul, hq, mul_neg_one, neg_mul]
    split <;> simp
  · exact fun s _ _ e => hn (mul_left_cancel (e.trans (mul_one s).symm))
  · exact fun _ _ => mem_univ _
  · intro s _
    rw [mul_assoc, hs, mul_one]

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
