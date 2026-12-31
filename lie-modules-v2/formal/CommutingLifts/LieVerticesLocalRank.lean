module
public import CommutingLifts.LieVerticesLocalIndex
public import CommutingLifts.LieVerticesWordDoubling

/-!
# Multiplicity at a specified vertex as the rank of the local generator on a simple module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual.Model

open Module

variable {K G M Y ι : Type} [Field K] [Group G] [Fintype G] {P : Subgroup G}
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K (Weyl P)) Y] [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]
    [Fintype ι] (c : Model K P M Y) (d : Parts K G M ι)

local notation "B" => MonoidAlgebra K (Weyl P)

variable [FiniteDimensional K M]
    {T D : Type} [AddCommGroup T] [Module K T] [Module (MonoidAlgebra K (Weyl P)) T]
    [IsScalarTower K (MonoidAlgebra K (Weyl P)) T]
    [AddCommGroup D] [Module K D] [Module (MonoidAlgebra K (Weyl P)) D]
    [IsScalarTower K (MonoidAlgebra K (Weyl P)) D]
    [IsSimpleModule (MonoidAlgebra K (Weyl P)) D]

theorem at_rank [FiniteDimensional K Y] (i : Y →ₗ[B] B) (hi : Function.Injective i)
    (w : Y) (hw : ∀ y, ∃ b : B, b • w = y)
    {f : T →ₗ[B] D} (hf : Head.Cover f)
    (split : ∀ h : End B D, ∃ a : K, ∀ y, h y = a • y) :
    Fintype.card (c.Matches d T) = finrank K (Algebra.lsmul K K D (i w)).range := by
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  let : Fintype (Weyl P) := Fintype.ofFinite _
  let : Projective B T := hf.projective
  obtain ⟨κ,fκ,⟨s⟩⟩ := c.refinement d
  rw [← Fintype.card_congr (c.localCopies d s (T := T))]
  exact (c.actualParts d s).cyclic_rank hf split i hi w hw

theorem ideal_rank (w : B)
    (model : Model K P M (Submodule.span B {w}))
    {f : T →ₗ[B] D} (hf : Head.Cover f)
    (split : ∀ h : End B D, ∃ a : K, ∀ y, h y = a • y) :
    Fintype.card (model.Matches d T) = finrank K (Algebra.lsmul K K D w).range := by
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  let : Fintype (Weyl P) := Fintype.ofFinite _
  let : Projective B T := hf.projective
  let I := Submodule.span B {w}
  let : FiniteDimensional K B := Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  let : FiniteDimensional K I := Module.Finite.of_injective (I.subtype.restrictScalars K)
    I.subtype_injective
  obtain ⟨κ,fκ,⟨s⟩⟩ := model.refinement d
  rw [← Fintype.card_congr (model.localCopies d s (T := T))]
  exact Parts.principal_rank hf split w (model.actualParts d s)

end Actual.Model

namespace Word.Frame

open Dynkin Actual Module

variable {K : Type} [Field K] [CharP K 2] {n m : ℕ} {P : Subgroup (Sn n)}
    {z : Sn n} (F : Frame P z m)

def comparison (K : Type) [Field K] [CharP K 2] (F : Frame P z m) :
    Model K P (lie K n) (F.target K) where
  iso := F.algebra K
  natural := F.equivariant

local notation "B" => MonoidAlgebra K (Weyl P)

theorem vertex_rank {ι : Type} [Fintype ι] (d : Parts K (Sn n) (lie K n) ι)
    {T D : Type} [AddCommGroup T] [Module K T] [Module B T]
    [IsScalarTower K B T] [AddCommGroup D] [Module K D] [Module B D]
    [IsScalarTower K B D] [IsSimpleModule B D]
    {f : T →ₗ[B] D} (hf : Head.Cover f)
    (split : ∀ h : End B D, ∃ a : K, ∀ y, h y = a • y) :
    Fintype.card ((F.comparison K).Matches d T) =
      finrank K (Algebra.lsmul K K D (F.generator K)).range := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  exact Model.ideal_rank d _ (F.comparison K) hf split

end Word.Frame

end LieVertices

end
end CommutingLifts
