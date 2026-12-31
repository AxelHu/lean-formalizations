module

public import CommutingLifts.LieVerticesLocalSplitLocalModel

/-!
# Local endomorphism ring and indecomposability over the actual local lattice
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

open Smith

variable {G A L V : Type} [Group G] [AddCommGroup A] [AddCommGroup L] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (Zp p) L] [Module (ZMod p) V]
    {ρ : Representation ℤ G A} {ρp : Representation (ZMod p) G V}
    {ρl : Representation (Zp p) G L} {f : A →ₗ[ℤ] V}
    (hf : MapLift.Change ρ ρp f)
    (a : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl a]
    (ha : ∀ t x, a (ρ t x) = ρl t (a x))
variable [Free ℤ A] [Module.Finite ℤ A]
    (h : Actual.Indecomposable (MonoidAlgebra (ZMod p) G) ρp.asModule)

include hf a ha h in
theorem localized : Local ρl := by
  let := local_free (p := p) a
  let := local_finite (p := p) a
  let := residueAlgebra p
  let := residueModule p V
  let := residueTower p V
  exact of_prime_field (residue_base a hf.toExtension) (residue_move hf a ha) h

include hf a ha h in
theorem localized_indecomposable :
    Actual.Indecomposable (MonoidAlgebra (Zp p) G) ρl.asModule := by
  let : Nontrivial V := h.1
  let : Nontrivial L := (residue_surjective hf a).nontrivial
  exact indecomposable ρl (localized hf a ha h)

include hf a ha h in
theorem localized_ring :
    IsLocalRing (Module.End (MonoidAlgebra (Zp p) G) ρl.asModule) := by
  let : Nontrivial V := h.1
  let : Nontrivial L := (residue_surjective hf a).nontrivial
  exact local_ring ρl (localized hf a ha h)

end
end CommutingLifts.LieVertices.LocalSplit
