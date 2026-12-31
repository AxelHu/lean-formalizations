module

public import CommutingLifts.LieVerticesTorsionBaseMembership

/-!
# The localized map on torsion submodules
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TorsionBase
noncomputable section

open TensorProduct

variable {R M N : Type*} [CommRing R] (D : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization D S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[R] N)

/-- Apply f to torsion elements, retaining the actual image in N. -/
def restrict : ↥(Submodule.torsion R M) →ₗ[R] ↥(Submodule.torsion S N) where
  toFun x := ⟨f x.val,torsion_map D S f _ x.property⟩
  map_add' x y := Subtype.ext (map_add f x.val y.val)
  map_smul' r x := Subtype.ext (map_smul f r x.val)

@[simp] theorem restrict_val (x : Submodule.torsion R M) :
    (restrict D S f x).val = f x.val := rfl

variable [IsDomain R] [IsDomain S] [IsLocalizedModule D f]

/-- In a localization of domains, the restriction to torsion is again
a localization, even for modules that are not finitely generated. -/
theorem restrict_localized : IsLocalizedModule D (restrict D S f) where
  map_units d := by
    rw [← (Algebra.lsmul R (A := S) R ↥(Submodule.torsion S N)).commutes]
    exact (IsLocalization.map_units S d).map _
  surj y := by
    obtain ⟨⟨x,d⟩,he⟩ := IsLocalizedModule.surj D f y.val
    change d.val • y.val = f x at he
    have hx : x ∈ Submodule.torsion R M := by
      rw [← torsion_iff D S f,← he,← IsScalarTower.algebraMap_smul S]
      exact Submodule.smul_mem _ _ y.property
    exact ⟨⟨⟨x,hx⟩,d⟩,Subtype.ext he⟩
  exists_of_eq := by
    intro x y he
    have eq : f x.val = f y.val := congrArg Subtype.val he
    obtain ⟨t,ht⟩ := IsLocalizedModule.exists_of_eq (S := D) eq
    exact ⟨t,Subtype.ext ht⟩

/-- The canonical torsion comparison attached to any given localization map. -/
def torsionEquiv : S ⊗[R] ↥(Submodule.torsion R M) ≃ₗ[S] ↥(Submodule.torsion S N) :=
  ((isLocalizedModule_iff_isBaseChange D S _).mp (restrict_localized D S f)).equiv

@[simp] theorem torsionEquiv_tmul (s : S) (x : Submodule.torsion R M) :
    (torsionEquiv D S f (s ⊗ₜ[R] x)).val = s • f x.val := by
  exact congrArg Subtype.val
    (((isLocalizedModule_iff_isBaseChange D S _).mp
      (restrict_localized D S f)).equiv_tmul s x)

end
end CommutingLifts.LieVertices.TorsionBase
