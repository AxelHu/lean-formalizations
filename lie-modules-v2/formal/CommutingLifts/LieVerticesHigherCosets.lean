module

public import CommutingLifts.LieVerticesHigherAllComplements

/-!
# The actual quotient by a graph complement and its inverse labels
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Line

variable {G B : Type} [Group G] [CommGroup B]

variable (φ : G →* B)

abbrev Cosets := (G × B) ⧸ (label φ).ker

theorem quot_eq (x y : G × B) :
    (QuotientGroup.mk x : Cosets φ) = QuotientGroup.mk y ↔ label φ x = label φ y := by
  rw [QuotientGroup.eq,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]

def coord : B ≃ Cosets φ :=
  Equiv.ofBijective (fun b => QuotientGroup.mk (1,b⁻¹)) (by
    constructor
    · intro a b h
      exact inv_injective
        ((transverse φ _).symm.trans (((quot_eq φ _ _).mp h).trans (transverse φ _)))
    intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨(label φ x)⁻¹,(quot_eq φ _ _).mpr ?_⟩
    rw [transverse,inv_inv])

theorem coord_move (g : G × B) (b : B) :
    g⁻¹ • coord φ b = coord φ (b * label φ g) := by
  change (QuotientGroup.mk (g⁻¹ * (1,b⁻¹)) : Cosets φ) =
    QuotientGroup.mk (1,(b * label φ g)⁻¹)
  rw [quot_eq,map_mul,map_inv,transverse,transverse,mul_inv_rev]

end Line

end
end CommutingLifts.LieVertices.Higher
