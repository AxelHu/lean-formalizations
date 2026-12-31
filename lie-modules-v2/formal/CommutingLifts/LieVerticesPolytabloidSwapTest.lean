module

public import CommutingLifts.LieVerticesPolytabloidSubfamily

/-!
# A spanning test avoiding the complete matrix of fillings
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) (K : Type) [Field K]
variable {I : Type} [Fintype I] {f : I → Sn n}

/-- A nonempty family spans as soon as the transposition translates
of its own columns admit coordinate expressions in the same matrix.
The full orbit matrix need never be formed. -/
theorem full_iff_swaps (i₀ : I) : t.Full K f ↔
    ∀ x y : Letter n, x ≠ y → ∀ i, ∃ z : I → K, (t.B K f).mulVec z =
      t.coords K (t.orbit K (Equiv.swap x y * f i)).val := by
  constructor
  · exact fun h x y _ i => (t.full_iff_range K).mp h _
  intro h
  let A := Submodule.span K (Set.range fun i => t.orbit K (f i))
  have stable (x y : Letter n) (hne : x ≠ y) (u : t.specht K) (hu : u ∈ A) :
      monomial K (Equiv.swap x y) • u ∈ A := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      rw [← t.orbit_mul]
      exact (columns_contains (t.coords K) (fun j => t.orbit K (f j)) _).mp (h x y hne i)
    | zero => rw [smul_zero]; exact A.zero_mem
    | add u v _ _ hu hv => rw [smul_add]; exact A.add_mem hu hv
    | smul a u _ hu => rw [smul_comm]; exact A.smul_mem a hu
  have orbit_mem (g : Sn n) : t.orbit K (g * f i₀) ∈ A := by
    induction g using Equiv.Perm.swap_induction_on with
    | one => rw [one_mul]; exact Submodule.subset_span ⟨i₀, rfl⟩
    | swap_mul g x y hne hg =>
      rw [mul_assoc, t.orbit_mul]
      exact stable x y hne _ hg
  apply (t.full_iff_range K).mpr
  intro g
  have hg := orbit_mem (g * (f i₀)⁻¹)
  rw [inv_mul_cancel_right] at hg
  exact (columns_contains (t.coords K) (fun j => t.orbit K (f j)) _).mpr hg

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
