module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Torsion of a module and of its localization
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TorsionBase
noncomputable section

open TensorProduct

variable {R M N : Type*} [CommRing R] (D : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization D S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[R] N)

include D in
/-- A regular annihilator remains regular on passage to a localization. -/
theorem torsion_map (x : M) (hx : x ∈ Submodule.torsion R M) :
    f x ∈ Submodule.torsion S N := by
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp hx
  refine ⟨⟨algebraMap R S a.val, IsLocalization.nonZeroDivisors_le_comap D S a.property⟩,?_⟩
  change algebraMap R S a.val • f x = 0
  change a.val • x = 0 at ha
  rw [IsScalarTower.algebraMap_smul,← map_smul,ha,map_zero]

variable [IsDomain R] [IsDomain S] [IsLocalizedModule D f]

include D in
/-- If the image of x is torsion, first clear the denominator of an
annihilator in the localized ring. A second denominator kills the residual
element in the source, without any assumption that f is injective. -/
theorem torsion_iff (x : M) :
    f x ∈ Submodule.torsion S N ↔ x ∈ Submodule.torsion R M := by
  refine ⟨?_,torsion_map D S f x⟩
  intro hx
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp hx
  change a.val • f x = 0 at ha
  obtain ⟨⟨r,d⟩,hr⟩ := IsLocalization.surj D a.val
  change a.val * algebraMap R S d.val = algebraMap R S r at hr
  have hr0 : r ≠ 0 := by
    intro h
    rw [h,map_zero] at hr
    exact mul_ne_zero (nonZeroDivisors.coe_ne_zero a) (IsLocalization.map_units S d).ne_zero hr
  have he : f (r • x) = 0 := by
    rw [map_smul,← IsScalarTower.algebraMap_smul S,← hr,mul_comm,mul_smul,ha,smul_zero]
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_zero_iff D f).mp he
  have ht0 : t.val ≠ 0 := by
    intro h
    exact (IsLocalization.map_units S t).ne_zero (by rw [h,map_zero])
  refine ⟨⟨t.val * r,mem_nonZeroDivisors_of_ne_zero (mul_ne_zero ht0 hr0)⟩,?_⟩
  change (t.val * r) • x = 0
  rw [mul_smul]
  exact ht

end
end CommutingLifts.LieVertices.TorsionBase
