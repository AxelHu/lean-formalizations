module

public import CommutingLifts.LieVerticesLocalSplitResidueEnd

/-!
# The local alternative on actual induced function lattices
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

open Smith

variable {G A L V : Type} [Group G] [Fintype G] {P : Subgroup G} [AddCommGroup A] [AddCommGroup L] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (Zp p) L] [Module (ZMod p) V]
    {ρ : Representation ℤ P A} {ρp : Representation (ZMod p) P V}
    {ρl : Representation (Zp p) P L} {f : A →ₗ[ℤ] V}
    (hf : MapLift.Change ρ ρp f)
    (a : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl a]
    (ha : ∀ t x, a (ρ t x) = ρl t (a x))
variable [Free ℤ A] [Module.Finite ℤ A]
    (h : Actual.Indecomposable (MonoidAlgebra (ZMod p) G) (Norms.act ρp).asModule)

include hf a ha h in
theorem induced_local : Local (Norms.act ρl) := by
  let := MapInduce.local_one ρ ρl a ha
  exact localized (MapInduce.field_one hf) (MapInduce.induce ρ ρl a ha)
    (MapInduce.induce_move ρ ρl a ha) h

include hf a ha h in
theorem induced_indecomposable :
    Actual.Indecomposable (MonoidAlgebra (Zp p) G) (Norms.act ρl).asModule := by
  let := MapInduce.local_one ρ ρl a ha
  exact localized_indecomposable (MapInduce.field_one hf) (MapInduce.induce ρ ρl a ha)
    (MapInduce.induce_move ρ ρl a ha) h

include hf a ha h in
theorem induced_ring :
    IsLocalRing (Module.End (MonoidAlgebra (Zp p) G) (Norms.act ρl).asModule) := by
  let := MapInduce.local_one ρ ρl a ha
  exact localized_ring (MapInduce.field_one hf) (MapInduce.induce ρ ρl a ha)
    (MapInduce.induce_move ρ ρl a ha) h

end
end CommutingLifts.LieVertices.LocalSplit
