module

public import CommutingLifts.LieVerticesStandardColumnsCrowding
public import CommutingLifts.LieVerticesStandardColumnsGrowth

/-!
# Straightening by two finite extremal choices
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) (K : Type) [Field K]

theorem orbit_col (g : Sn n) (d : t.colGroup) :
    t.orbit K (g * d.val) = eps K d.val • t.orbit K g := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower, t.orbit_eq, t.orbit_eq, smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft d)
  intro c
  change _ = eps K d.val • eps K (d.val * c.val) • t.delta K (t.tab (g * (d.val * c.val)))
  rw [mul_assoc, eps_mul, smul_smul, ← mul_assoc (eps K d.val), eps_sq, one_mul]

theorem orbit_swap (g : Sn n) {x y : Letter n} (hc : t.col x = t.col y) (hn : x ≠ y) :
    t.orbit K (g * Equiv.swap x y) = -t.orbit K g := by
  let d : t.colGroup := ⟨Equiv.swap x y, swap_mem hc⟩
  have he : eps K d.val = -1 := by
    change eps K (Equiv.swap x y) = _
    simp [eps, Equiv.Perm.sign_swap hn]
  rw [show Equiv.swap x y = d.val from rfl, t.orbit_col, he]
  exact neg_one_smul K (t.orbit K g)

/-- A counterexample with maximal column score, and then maximal row score,
would be column-strict by a single swap and row-strict by a Garnir relation. -/
theorem straighten (hw : Antitone t.width) (V : Submodule K (t.specht K))
    (hv : ∀ g, t.Standard g → t.orbit K g ∈ V) (g₀ : Sn n) : t.orbit K g₀ ∈ V := by
  by_contra h₀
  let A := univ.filter (fun g => t.orbit K g ∉ V)
  have ha : g₀ ∈ A := mem_filter.mpr ⟨mem_univ _, h₀⟩
  obtain ⟨a, ha, hmax⟩ := A.exists_max_image t.colScore ⟨_, ha⟩
  let B := A.filter (fun g => t.colScore g = t.colScore a)
  have hb : a ∈ B := mem_filter.mpr ⟨ha, rfl⟩
  obtain ⟨g, hg, hrow⟩ := B.exists_max_image t.rowScore ⟨_, hb⟩
  obtain ⟨hga, he⟩ := mem_filter.mp hg
  have hbad : t.orbit K g ∉ V := (mem_filter.mp hga).2
  have hs : t.ColumnStrict g := by
    intro x y hc hr
    have hn : x ≠ y := fun h => hr.ne (congrArg t.row h)
    by_contra h
    have hlt := lt_of_le_of_ne (le_of_not_gt h) (g.injective.ne hn.symm)
    apply (t.rowScore_swap hlt hr).not_ge
    apply hrow
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · intro hu
      let d : t.colGroup := ⟨Equiv.swap x y, swap_mem hc⟩
      have hmul := t.orbit_col K (g * Equiv.swap x y) d
      change t.orbit K (g * Equiv.swap x y * Equiv.swap x y) = _ at hmul
      rw [mul_assoc, Equiv.swap_mul_self, mul_one] at hmul
      exact hbad (hmul.symm ▸ V.smul_mem (eps K d.val) hu)
    · exact (t.colScore_eq g (swap_mem hc)).trans he
  apply hbad
  apply hv
  refine ⟨hs, ?_⟩
  intro x y hr hc
  have hn : x ≠ y := fun h => hc.ne (congrArg t.col h)
  by_contra h
  have hlt := lt_of_le_of_ne (le_of_not_gt h) (g.injective.ne hn.symm)
  apply hbad
  apply t.garnir_mem K (t.belt_cancels hw hr hc)
  intro s hne
  by_contra hz
  have he' := hmax (g * s.val) (mem_filter.mpr ⟨mem_univ _, hz⟩)
  exact (t.belt_grows hs hc hlt s hne).not_ge (he'.trans he.symm.le)

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
