import CommutingLifts.LieVerticesCycloQuotIntegers
import CommutingLifts.LieVerticesTorsionBaseFinite
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Domain
import Mathlib.LinearAlgebra.Dimension.Localization

namespace DotLie39.SmithSixInteger
open Module NumberField nonZeroDivisors
open CommutingLifts.LieVertices
noncomputable section

variable {F : Type} [Field F] [NumberField F]
variable {V : Type} [AddCommGroup V] [Module (𝓞 F) V]


/-- Rank of the actual range commutes with passage to a fraction field,
without assuming the range is free over the original domain. -/
theorem range_finrank_fraction {R L W : Type} [CommRing R] [IsDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    [AddCommGroup W] [Module R W] (f : W →ₗ[R] W) :
    finrank L (f.baseChange L).range = finrank R f.range := by
  let a := TensorProduct.mk R L f.range 1
  let b := TensorProduct.mk R L W 1
  let g := f.range.subtype.baseChange L
  have he : g.restrictScalars R =
      IsLocalizedModule.map R⁰ a b f.range.subtype := by
    apply IsLocalizedModule.ext R⁰ a (IsLocalizedModule.map_units b)
    rw [IsLocalizedModule.map_comp]
    ext x
    simp [a,b,g,LinearMap.baseChange_tmul]
  have hi : Function.Injective g := by
    change Function.Injective (g.restrictScalars R)
    rw [he]
    exact IsLocalizedModule.map_injective R⁰ a b _ (Submodule.injective_subtype _)
  rw [LinearMap.range_baseChange]
  exact (LinearEquiv.ofInjective g hi).symm.finrank_eq.trans
    (TensorProduct.isBaseChange R f.range L).finrank_eq

/-- Actual integer rank of the restricted scalar linear operator. -/
theorem integer_range_rank [IsCyclotomicExtension {6} ℚ F] (f : V →ₗ[𝓞 F] V) :
    finrank ℤ (f.restrictScalars ℤ).range = 2 * finrank F (f.baseChange F).range := by
  rw [LinearMap.range_restrictScalars]
  change finrank ℤ f.range = _
  rw [← Algebra.IsAlgebraic.finrank_mul_finrank ℤ (𝓞 F) f.range,
    CycloQuot.integer_rank 6 F, range_finrank_fraction f]
  rw [show Nat.totient 6 = 2 by decide]

/-- Elementwise integer and order torsion agree exactly on any module
over the integer ring of a number field. -/
theorem torsion_eq_restrict (M : Type) [AddCommGroup M] [Module (𝓞 F) M] :
    Submodule.torsion ℤ M = (Submodule.torsion (𝓞 F) M).restrictScalars ℤ := by
  ext x
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff x).mp h
    change x ∈ Submodule.torsion (𝓞 F) M
    apply (Submodule.mem_torsion_iff x).mpr
    refine ⟨⟨algebraMap ℤ (𝓞 F) (a : ℤ),mem_nonZeroDivisors_of_ne_zero ?_⟩,?_⟩
    · exact fun h0 => nonZeroDivisors.ne_zero a.property ((FaithfulSMul.algebraMap_injective ℤ (𝓞 F)) (h0.trans (map_zero _).symm))
    · exact (IsScalarTower.algebraMap_smul (𝓞 F) (a : ℤ) x).trans ha
  · intro h
    change x ∈ Submodule.torsion (𝓞 F) M at h
    obtain ⟨a,ha⟩ := TorsionBase.integer_torsion (𝓞 F) M (x := ⟨x,h⟩)
    exact (Submodule.mem_torsion_iff x).mpr ⟨a,congrArg Subtype.val ha⟩

def torsionCongr {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃ₗ[ℤ] N) : Submodule.torsion ℤ M ≃ₗ[ℤ] Submodule.torsion ℤ N where
  toFun x := ⟨e x, by
    obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff x.val).mp x.property
    exact (Submodule.mem_torsion_iff _).mpr ⟨a, by
      change (a : ℤ) • e x.val = 0
      rw [← map_smul,e.map_eq_zero_iff]
      exact ha⟩⟩
  invFun x := ⟨e.symm x, by
    obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff x.val).mp x.property
    exact (Submodule.mem_torsion_iff _).mpr ⟨a, by
      change (a : ℤ) • e.symm x.val = 0
      rw [← map_smul,e.symm.map_eq_zero_iff]
      exact ha⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)
  map_smul' z x := Subtype.ext (e.map_smul z x.val)

/-- This is the actual integer cokernel torsion, not the torsion of
an independently constructed matrix. -/
def integerTorsionEquiv (f : V →ₗ[𝓞 F] V) :
    Submodule.torsion ℤ (V ⧸ (f.restrictScalars ℤ).range) ≃ₗ[ℤ]
    Submodule.torsion (𝓞 F) (V ⧸ f.range) := by
  rw [LinearMap.range_restrictScalars]
  exact (torsionCongr (Submodule.Quotient.restrictScalarsEquiv ℤ f.range)).trans
    (LinearEquiv.ofEq _ _ (torsion_eq_restrict (F := F) (V ⧸ f.range)))


end
end DotLie39.SmithSixInteger
