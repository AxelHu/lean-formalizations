module

public import CommutingLifts.LieVerticesSmithAction

/-!
# Norm coverage and restriction

Pass between a subgroup of a subgroup and its image in the
ambient group. This permits a single local datum on actual
p-subgroups, with no nested subgroup hypotheses.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Norms

variable {G R M : Type} [Group G] [Fintype G] [CommRing R] [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) (P : Subgroup G) (Q : Subgroup P)

theorem nested_norm (z : M) :
    (sub ρ (Q.map P.subtype)).norm z = (sub (sub ρ P) Q).norm z := by
  rw [norm_apply,norm_apply,
    ← (Q.equivMapOfInjective P.subtype P.subtype_injective).toEquiv.sum_comp]
  rfl

omit [Fintype G] in
theorem nested_fixed {x : M} :
    x ∈ fixed (sub ρ (Q.map P.subtype)) ↔ x ∈ fixed (sub (sub ρ P) Q) := by
  let e := Q.equivMapOfInjective P.subtype P.subtype_injective
  constructor
  · exact fun h g => h (e g)
  · intro h y
    obtain ⟨g,rfl⟩ := e.surjective y
    exact h g

theorem covered_sub (h : Covered ρ) : Covered (sub ρ P) := by
  intro Q x hx
  obtain ⟨y,hy⟩ := h (Q.map P.subtype) ((nested_fixed ρ P Q).mpr hx)
  exact ⟨y,(nested_norm ρ P Q y).symm.trans hy⟩

theorem norm_fixed (x : M) : ρ.norm x ∈ fixed ρ := by
  intro g
  rw [norm_apply,map_sum]
  simp only [← mul_apply_eq_comp,← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun u => ρ u x)

theorem equality (h : Covered ρ) (H : Subgroup G) :
    fixed (sub ρ H) = LinearMap.range (sub ρ H).norm := by
  apply le_antisymm (h H)
  rintro _ ⟨x,rfl⟩
  exact norm_fixed _ x

end
end CommutingLifts.LieVertices.Smith
