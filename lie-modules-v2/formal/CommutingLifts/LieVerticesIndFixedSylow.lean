module

public import CommutingLifts.LieVerticesIndFixedRetract

/-!
# The splitting over the local integers through any Sylow subgroup
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {G T : Type} [Group G] [Finite G] [Group T]
    (φ : G →* T) (hφ : Function.Surjective φ) (P : Sylow p G) (ht : IsPGroup p T)

include hφ ht in
/-- A Sylow subgroup still maps onto a p-group quotient. -/
theorem sylow_surjective : Function.Surjective (φ.comp P.toSubgroup.subtype) := by
  have ht' : P.toSubgroup.map φ = ⊤ :=
    ((P.mapSurjective hφ).maximal_isPGroup.eq_of_ge (ht.to_subgroup ⊤) le_top).symm
  intro t
  have h : t ∈ P.toSubgroup.map φ := by rw [ht']; exact Subgroup.mem_top _
  obtain ⟨g,hg,e⟩ := Subgroup.mem_map.mp h
  exact ⟨⟨g,hg⟩,e⟩

include hφ ht in
theorem sylow_unit : IsUnit (P.toSubgroup.relIndex φ.ker : Smith.Zp p) := by
  rw [index_eq φ P.toSubgroup (sylow_surjective φ hφ P ht)]
  let _ := Fintype.ofFinite G
  exact Smith.sylow_index_unit p P

/-- Over the local integers both conditions on the subgroup follow
from the Sylow property and the p-group hypothesis on the target. -/
def sylow {A : Type} [AddCommGroup A] [Module (Smith.Zp p) A]
    (ρ : Representation (Smith.Zp p) G A) :
    Retract (deflate ρ φ hφ)
      (deflate (Norms.sub ρ P.toSubgroup) (φ.comp P.toSubgroup.subtype)
        (sylow_surjective φ hφ P ht)) :=
  retract ρ φ hφ P.toSubgroup (sylow_surjective φ hφ P ht) (sylow_unit φ hφ P ht)

end
end CommutingLifts.LieVertices.IndFixed
