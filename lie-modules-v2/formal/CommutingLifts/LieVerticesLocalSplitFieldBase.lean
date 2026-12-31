module

public import CommutingLifts.LieVerticesLocalSplitBaseLocal

/-!
# A finite free lattice with indecomposable residue representation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

variable {R S A B : Type} [CommRing R] [Field S] [Algebra R S]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module S B]
    [IsScalarTower R S B] {f : A →ₗ[R] B} (hf : IsBaseChange S f)

variable {G : Type} [Group G] {ρ : Representation R G A} {σ : Representation S G B}
    (ha : ∀ t x, f (ρ t x) = σ t (f x))
variable [Free R A] [Module.Finite R A] [IsLocalHom (algebraMap R S)]
    (h : Actual.Indecomposable (MonoidAlgebra S G) σ.asModule)

include hf ha h in
theorem of_field : Local ρ := by
  let := finite_target hf
  exact of_base hf ha (field σ h)

include hf ha h in
theorem base_indecomposable :
    Actual.Indecomposable (MonoidAlgebra R G) ρ.asModule := by
  let := nontrivial_source hf h.1
  exact indecomposable ρ (of_field hf ha h)

include hf ha h in
theorem base_ring :
    IsLocalRing (Module.End (MonoidAlgebra R G) ρ.asModule) := by
  let := nontrivial_source hf h.1
  exact local_ring ρ (of_field hf ha h)

end
end CommutingLifts.LieVertices.LocalSplit
