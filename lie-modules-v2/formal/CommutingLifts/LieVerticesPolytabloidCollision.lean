module

public import CommutingLifts.LieVerticesPolytabloidCross

/-!
# Column orbits and cancelling transpositions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n)

/-- A repeated crossed cell gives a column transposition fixing the row tabloid. -/
theorem collision (g : Sn n) (hg : ¬ Function.Injective (t.cross g)) :
    ∃ q : t.colGroup, q ≠ 1 ∧ q * q = 1 ∧
      Equiv.Perm.sign q.val = -1 ∧ q.val • t.tab g = t.tab g := by
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hg
  have hr : Equiv.swap x y ∈ t.rowGroup := swap_mem (congrArg Prod.fst hxy)
  have hc : Equiv.swap (g x) (g y) ∈ t.colGroup := swap_mem (congrArg Prod.snd hxy)
  have hne' : g x ≠ g y := g.injective.ne hne
  refine ⟨⟨_, hc⟩, ?_, Subtype.ext (Equiv.swap_mul_self _ _), Equiv.Perm.sign_swap hne', ?_⟩
  · intro h
    have he : Equiv.swap (g x) (g y) = (1 : Sn n) := congrArg Subtype.val h
    exact hne' (by simpa using (Equiv.Perm.congr_fun he (g x)).symm)
  · change Equiv.swap (g x) (g y) • t.tab g = _
    rw [t.smul_tab, Equiv.swap_apply_apply, inv_mul_cancel_right]
    exact QuotientGroup.mk_mul_of_mem g hr

/-- Every tabloid is in the column orbit of the base tabloid or admits a
sign-reversing involution in its column stabilizer. -/
theorem tabloid_cases (a : t.Tabloid) :
    (∃ c : t.colGroup, a = t.tab c.val) ∨
    ∃ q : t.colGroup, q ≠ 1 ∧ q * q = 1 ∧
      Equiv.Perm.sign q.val = -1 ∧ q.val • a = a := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  by_cases h : Function.Injective (t.cross g)
  · obtain ⟨c, r, rfl⟩ := t.factor g h
    exact Or.inl ⟨c, QuotientGroup.mk_mul_of_mem _ r.property⟩
  · exact Or.inr (t.collision g h)

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
