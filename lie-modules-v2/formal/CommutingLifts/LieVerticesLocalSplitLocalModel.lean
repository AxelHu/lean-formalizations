module

public import CommutingLifts.LieVerticesLocalSplitResidueChange

/-!
# Freeness and equivariant residue coordinates for localized integral models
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

include a in
theorem local_free [Free ℤ A] : Free (Zp p) L :=
  Free.of_basis (MapLift.localBasis (p := p) a (Free.chooseBasis ℤ A))

include a p in
theorem local_finite [Free ℤ A] [Module.Finite ℤ A] : Module.Finite (Zp p) L :=
  Module.Finite.of_basis (MapLift.localBasis (p := p) a (Free.chooseBasis ℤ A))

include hf ha in
theorem residue_move [Module (Zp p) V] (t : G) (y : L) :
    linearResidue (p := p) a f (ρl t y) = ρp t (linearResidue (p := p) a f y) := by
  have h := MapInduce.residue_move a f hf.move ha t y
  rw [← linearResidue_eq a f] at h
  exact h

include hf in
omit [Module (Zp p) L] in
theorem residue_surjective : Function.Surjective (MapInduce.residue (p := p) a f) := by
  intro y
  obtain ⟨x,rfl⟩ := MapLift.surjective hf.toExtension y
  exact ⟨a x,MapInduce.residue_apply _ _ _⟩

end
end CommutingLifts.LieVertices.LocalSplit
