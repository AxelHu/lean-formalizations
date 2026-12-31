module

public import CommutingLifts.LieVerticesStandardColumnsTriangular
public import CommutingLifts.LieVerticesStandardColumnsRanks
public import CommutingLifts.LieVerticesStandardColumnsLabels

/-!
# The standard polytabloid basis over any field
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) (K : Type) [Field K]

/-- Pick a nonzero coefficient of maximal row score and evaluate at
its own row tabloid. All the other terms with nonzero coefficient vanish. -/
theorem standard_independent :
    LinearIndependent K (fun g : t.Standards => t.orbit K g.val) := by
  apply (Fintype.linearIndependent_iff (R := K) (M := ↥(t.specht K))
    (v := fun g : t.Standards => t.orbit K g.val)).mpr
  intro b hb i
  by_contra hi
  let A := univ.filter (fun g => b g ≠ 0)
  have ha : i ∈ A := mem_filter.mpr ⟨mem_univ _, hi⟩
  obtain ⟨g, hg, hmax⟩ := A.exists_max_image (fun g => t.rowScore g.val) ⟨i, ha⟩
  have hz := congrArg (fun v : t.specht K => t.coords K v.val (t.tab g.val)) hb
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, Submodule.coe_zero, map_zero, Pi.zero_apply] at hz
  rw [sum_eq_single g] at hz
  · rw [t.orbit_diagonal, smul_eq_mul, mul_one] at hz
    exact (mem_filter.mp hg).2 hz
  · intro j _ hne
    by_cases hj : b j = 0
    · rw [hj, zero_smul]
    have he := hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
    have hn : g.val ≠ j.val := fun e => hne (Subtype.ext e.symm)
    rw [t.orbit_off_diagonal K g.property j.property hn he, smul_zero]
  · exact fun h => False.elim (h (mem_univ _))

def standardBasis (hw : Antitone t.width) : Basis t.Standards K (t.specht K) :=
  Basis.mk (t.standard_independent K) (show ⊤ ≤ Submodule.span K
    (Set.range fun g : t.Standards => t.orbit K g.val) from (t.full_standard K hw).ge)

theorem standardBasis_apply (hw : Antitone t.width) (g : t.Standards) :
    t.standardBasis K hw g = t.orbit K g.val :=
  Basis.mk_apply _ _ _

theorem specht_finrank (hw : Antitone t.width) :
    finrank K (t.specht K) = Fintype.card t.Standards :=
  finrank_eq_card_basis (t.standardBasis K hw)

theorem standard_matrix_rank (hw : Antitone t.width) :
    (t.standardB K).rank = Fintype.card t.Standards := by
  unfold standardB B
  rw [columns_rank, show Submodule.span K
    (Set.range fun g : t.Standards => t.orbit K (t.standardColumns g)) = ⊤ from
    t.full_standard K hw, finrank_top, t.specht_finrank K hw]

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
