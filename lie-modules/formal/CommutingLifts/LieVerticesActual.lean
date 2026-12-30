module
public import CommutingLifts.LieVerticesProper
public import CommutingLifts.LieVerticesObstruction

/-!
# The actual conjugation action on module endomorphisms and its invariants
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

variable (K G M : Type) [Field K] [Group G] [AddCommGroup M] [Module K M]
  [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]

def act : G →* Module.End K M :=
  (Algebra.lsmul K K M).toMonoidHom.comp (MonoidAlgebra.of K G)

@[simp] theorem act_apply (g : G) (x : M) :
    act K G M g x = MonoidAlgebra.of K G g • x := rfl

/-- Scoped to avoid changing action inference for modules in other developments. -/
scoped instance endAction : MulSemiringAction G (Module.End K M) where
  smul g a := act K G M g * a * act K G M g⁻¹
  one_smul a := by
    change act K G M 1 * a * act K G M 1⁻¹ = a
    rw [inv_one, map_one, one_mul, mul_one]
  mul_smul g h a := by
    change act K G M (g * h) * a * act K G M (g * h)⁻¹ =
      act K G M g * (act K G M h * a * act K G M h⁻¹) * act K G M g⁻¹
    simp only [mul_inv_rev, map_mul, mul_assoc]
  smul_zero g := by
    change act K G M g * 0 * act K G M g⁻¹ = 0
    rw [mul_zero, zero_mul]
  smul_add g x y := by
    change act K G M g * (x + y) * act K G M g⁻¹ =
      act K G M g * x * act K G M g⁻¹ + act K G M g * y * act K G M g⁻¹
    rw [mul_add, add_mul]
  smul_one g := by
    change act K G M g * 1 * act K G M g⁻¹ = 1
    rw [mul_one, ← map_mul, mul_inv_cancel, map_one]
  smul_mul g a b := by
    change act K G M g * (a * b) * act K G M g⁻¹ =
      act K G M g * a * act K G M g⁻¹ * (act K G M g * b * act K G M g⁻¹)
    simp only [mul_assoc]
    rw [← mul_assoc (act K G M g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]

variable {K G M}

theorem conjugate_apply (g : G) (a : Module.End K M) (x : M) :
    (g • a) x = MonoidAlgebra.of K G g • a (MonoidAlgebra.of K G g⁻¹ • x) := rfl

theorem linear_of_generators {N : Type} [AddCommGroup N] [Module K N]
    [Module (MonoidAlgebra K G) N] [IsScalarTower K (MonoidAlgebra K G) N]
    (f : M →ₗ[K] N)
    (hf : ∀ (g : G) x, f (MonoidAlgebra.of K G g • x) = MonoidAlgebra.of K G g • f x)
    (r : MonoidAlgebra K G) (x : M) : f (r • x) = r • f x := by
  induction r using MonoidAlgebra.induction_on with
  | of g => exact hf g x
  | add a b ha hb => rw [add_smul, add_smul, map_add, ha, hb]
  | smul t a ha => rw [smul_assoc, smul_assoc, map_smul, ha]

def asLinear (a : invariantRing G (Module.End K M)) : Module.End (MonoidAlgebra K G) M where
  toFun := a.val
  map_add' := map_add a.val
  map_smul' := linear_of_generators a.val (by
    intro g x
    have h := DFunLike.congr_fun (a.property g) (MonoidAlgebra.of K G g • x)
    rw [conjugate_apply, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at h
    exact h.symm)

def asInvariant (K : Type) [Field K] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    (a : Module.End (MonoidAlgebra K G) M) : invariantRing G (Module.End K M) :=
  ⟨a.restrictScalars K, by
    intro g
    ext x
    rw [conjugate_apply, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
      map_smul, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]⟩

def invariantEquiv (K G M : Type) [Field K] [Group G] [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] :
    Module.End (MonoidAlgebra K G) M ≃+* invariantRing G (Module.End K M) where
  toFun := asInvariant K
  invFun := asLinear
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end Actual

end LieVertices

end
end CommutingLifts
