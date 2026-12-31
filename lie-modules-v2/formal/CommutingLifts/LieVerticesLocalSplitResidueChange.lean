module

public import CommutingLifts.LieVerticesLocalSplitResidueField

/-!
# The residue map is the actual base change of a localized integral lattice
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

open Smith

variable {A L V : Type} [AddCommGroup A] [AddCommGroup L] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (Zp p) L] [Module (ZMod p) V]
    (a : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl a]

attribute [local instance] MapLift.tower

theorem localization_base : IsBaseChange (Zp p) a :=
  (isLocalizedModule_iff_isBaseChange (primeIdeal p).primeCompl (Zp p) a).mp inferInstance

variable [Module (Zp p) V]

/-- Extend the integral map across the localization. -/
def linearResidue (f : A →ₗ[ℤ] V) : L →ₗ[Zp p] V :=
  (localization_base (p := p) a).lift f

omit [Module (ZMod p) V] in
@[simp] theorem linearResidue_apply (f : A →ₗ[ℤ] V) (x : A) :
    linearResidue (p := p) a f (a x) = f x :=
  (localization_base (p := p) a).lift_eq f x

theorem linearResidue_eq (f : A →ₗ[ℤ] V) :
    (linearResidue (p := p) a f).restrictScalars ℤ = MapInduce.residue (p := p) a f :=
  MapInduce.residue_unique a f _ (linearResidue_apply (p := p) a f)

variable [Algebra (Zp p) (ZMod p)] [IsScalarTower (Zp p) (ZMod p) V]
    [Free ℤ A] [Module.Finite ℤ A] {f : A →ₗ[ℤ] V}

theorem residue_base (hf : Extension (ZMod p) f) :
    IsBaseChange (ZMod p) (linearResidue (p := p) a f) := by
  let b := Free.chooseBasis ℤ A
  apply MapInduce.base_of_basis (MapLift.localBasis (p := p) a b) (MapLift.basis hf b)
  intro i
  rw [MapLift.localBasis_apply,linearResidue_apply,MapLift.basis_apply]

end
end CommutingLifts.LieVertices.LocalSplit
