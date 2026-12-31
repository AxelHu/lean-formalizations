module

public import CommutingLifts.LieVerticesLocalSplitEndReduction

/-!
# The reduction of every actual local endomorphism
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

attribute [local instance] residueAlgebra residueModule residueTower

/-- Reduction on the given lattices is defined for every endomorphism.
No integral lift of a local endomorphism is needed. -/
def residueEnd : Module.End (Zp p) L →+* Module.End (ZMod p) V :=
  reduceEnd (residue_base a hf.toExtension)

theorem residueEnd_apply (u : Module.End (Zp p) L) (y : L) :
    (residueEnd hf a u) (MapInduce.residue (p := p) a f y) =
      MapInduce.residue (p := p) a f (u y) := by
  rw [← linearResidue_eq a f]
  exact reduceEnd_apply (residue_base a hf.toExtension) u y

theorem residueEnd_unique (u : Module.End (Zp p) L) (v : Module.End (ZMod p) V)
    (h : ∀ y, v (MapInduce.residue (p := p) a f y) = MapInduce.residue (p := p) a f (u y)) :
    v = residueEnd hf a u := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := residue_surjective hf a x
  rw [h,residueEnd_apply]

include ha in
theorem residueEnd_move (u : Module.End (Zp p) L) (hu : u ∈ MapLift.hom ρl ρl) :
    residueEnd hf a u ∈ MapLift.hom ρp ρp :=
  descend (residue_base a hf.toExtension) (residue_move hf a ha) u hu

theorem residueEnd_local : IsLocalHom (residueEnd hf a) := by
  let := local_free (p := p) a
  let := local_finite (p := p) a
  let := to_prime_field (Zp p) p
  exact reduceEnd_local (residue_base a hf.toExtension)

theorem residueEnd_iff (u : Module.End (Zp p) L) :
    Function.Bijective (residueEnd hf a u) ↔ Function.Bijective u := by
  let := residueEnd_local hf a
  rw [← Module.End.isUnit_iff,← Module.End.isUnit_iff]
  exact ⟨IsUnit.of_map (residueEnd hf a) u, IsUnit.map (residueEnd hf a)⟩

end
end CommutingLifts.LieVertices.LocalSplit
