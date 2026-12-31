module
public import CommutingLifts.LieVerticesKernelLayer
public import CommutingLifts.LieVerticesFreeExpansion

/-!
# Reading the fixed subspace from a regular slice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Regular
structure Slice (K G H Y Z : Type) [Field K] [Group G] [Group H] [Fintype G]
    [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K G) Y] [IsScalarTower K (MonoidAlgebra K G) Y]
    [AddCommGroup Z] [Module K Z] [Module (MonoidAlgebra K H) Z] [IsScalarTower K (MonoidAlgebra K H) Z]
    extends Layer G H where
  entry : Z →ₗ[K] Y
  sign : H → K
  nz : ∀ h, sign h ≠ 0
  step : ∀ h z, act K G Y (inc h) (entry z) = sign h • entry (act K H Z h z)
  regular : Function.Bijective (expansion ((act K G Y).comp toLayer.U.subtype) entry)

namespace Slice

variable {G H K Z Y : Type} [Group G] [Group H] [Field K]
    [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K G) Y] [IsScalarTower K (MonoidAlgebra K G) Y]
    [AddCommGroup Z] [Module K Z] [Module (MonoidAlgebra K H) Z] [IsScalarTower K (MonoidAlgebra K H) Z]
    [Fintype G]

variable (D : Slice K G H Y Z)

abbrev restricted := (act K G Y).comp D.toLayer.U.subtype

def unfoldMap : (D.toLayer.U → Z) ≃ₗ[K] Y := LinearEquiv.ofBijective _ D.regular

theorem expand (f : D.toLayer.U → Z) :
    D.unfoldMap f = ∑ u : D.toLayer.U, act K G Y u.val (D.entry (f u)) :=
  expansion_apply D.restricted D.entry f

def atBase : Y →ₗ[K] Z := (LinearMap.proj (1 : D.toLayer.U)).comp D.unfoldMap.symm.toLinearMap

def fixed : Z →ₗ[K] Y := total D.restricted D.entry

theorem fixed_apply (z : Z) : D.fixed z = D.unfoldMap (fun _ => z) :=
  (expansion_const D.restricted D.entry z).symm

@[simp] theorem read_fixed (z : Z) : D.atBase (D.fixed z) = z := by
  rw [fixed_apply]
  change D.unfoldMap.symm (D.unfoldMap _) 1 = _
  rw [D.unfoldMap.symm_apply_apply]

theorem inj_fixed : Function.Injective D.fixed :=
  Function.LeftInverse.injective (g := D.atBase) D.read_fixed

theorem translate_apply (g : D.toLayer.U) (f : D.toLayer.U → Z) :
    D.unfoldMap (translate K D.toLayer.U Z g f) = act K G Y g.val (D.unfoldMap f) :=
  intertwine D.restricted D.entry g f

theorem stable (g : D.toLayer.U) (z : Z) :
    act K G Y g.val (D.fixed z) = D.fixed z := by
  rw [fixed_apply,← D.translate_apply]
  rfl

theorem generate_fixed {y : Y} (h : ∀ g : D.toLayer.U, act K G Y g.val y = y) :
    D.fixed (D.atBase y) = y := by
  obtain ⟨f,rfl⟩ := D.unfoldMap.surjective y
  have eq := unique_const (K := K) f
    (fun g => D.unfoldMap.injective ((D.translate_apply g f).trans (h g)))
  rw [fixed_apply]
  change D.unfoldMap (fun _ => D.unfoldMap.symm (D.unfoldMap f) 1) = _
  rw [D.unfoldMap.symm_apply_apply,eq]

end Slice
end Regular

end LieVertices

end
end CommutingLifts
