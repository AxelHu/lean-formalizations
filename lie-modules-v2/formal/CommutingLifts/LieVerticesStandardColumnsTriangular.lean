module

public import CommutingLifts.LieVerticesStandardColumnsUnique

/-!
# Triangularity in the row score
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) {g h : Sn n}

theorem rowScore_tab (he : t.tab g = t.tab h) : t.rowScore g = t.rowScore h := by
  let s := g⁻¹ * h
  have hs : s ∈ t.rowGroup := (t.tab_eq _ _).mp he
  have hmul : g * s = h := mul_inv_cancel_left _ _
  rw [← hmul, rowScore, Garnir.score_mul]
  exact sum_congr rfl fun z _ => by rw [t.rowGroup.inv_mem hs z]

private theorem strict_of_max (g : Sn n) (c : t.colGroup)
    (hm : ∀ d : t.colGroup, t.rowScore (g * d.val) ≤ t.rowScore (g * c.val)) :
    t.ColumnStrict (g * c.val) := by
  intro x y hc hr
  have hn : x ≠ y := fun e => hr.ne (congrArg t.row e)
  by_contra h
  have hlt := lt_of_le_of_ne (le_of_not_gt h) ((g * c.val).injective.ne hn.symm)
  apply (t.rowScore_swap hlt hr).not_ge
  let d : t.colGroup := ⟨Equiv.swap x y, swap_mem hc⟩
  rw [mul_assoc]
  exact hm (c * d)

/-- For a column-strict filling the original tabloid uniquely maximizes
the row score among terms of the signed column sum. -/
theorem rowScore_drop (hg : t.ColumnStrict g) (c : t.colGroup) (hn : c ≠ 1) :
    t.rowScore (g * c.val) < t.rowScore g := by
  obtain ⟨d, _, hd⟩ := univ.exists_max_image
    (fun d : t.colGroup => t.rowScore (g * d.val)) univ_nonempty
  have he := t.column_unique hg d (t.strict_of_max g d (fun e => hd e (mem_univ _)))
  subst d
  simp only [Subgroup.coe_one, mul_one] at hd
  by_contra! h
  exact hn (t.column_unique hg c
    (t.strict_of_max g c (fun e => (hd e (mem_univ _)).trans h)))

variable (K : Type) [Field K]

theorem orbit_diagonal (g : Sn n) : t.coords K (t.orbit K g).val (t.tab g) = 1 := by
  change t.coords K (monomial K g • t.poly K) (t.tab g) = 1
  rw [t.coords_smul, t.smul_tab, inv_mul_cancel, t.poly_base]

theorem orbit_off_diagonal (hg : t.Standard g) (hh : t.Standard h)
    (hne : g ≠ h) (he : t.rowScore h ≤ t.rowScore g) :
    t.coords K (t.orbit K h).val (t.tab g) = 0 := by
  rw [t.orbit_entry]
  refine sum_eq_zero fun c _ => ite_eq_right ?_
  intro htab
  by_cases hc : c = 1
  · rw [hc, Subgroup.coe_one, mul_one] at htab
    exact hne (t.row_unique hg.2 hh.2 htab)
  · exact (t.rowScore_drop hh.1 c hc).not_ge (he.trans (t.rowScore_tab htab).le)

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
