module
public import CommutingLifts.LieVerticesCycleCountBase
public import CommutingLifts.LieVerticesLocalSplitField

/-!
# Scalar extension of the group-algebra endomorphism ring
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AbsoluteSplit
noncomputable section

open Finset
open scoped Classical

open Module TensorProduct CycleCount

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (K : Type) [Field K] [Algebra k K] (ρ : Representation k G V)

abbrev EndG (ρ : Representation k G V) := Module.End (MonoidAlgebra k G) ρ.asModule

def forget : EndG ρ →+* Module.End k V where
  toFun := Smith.underlying ρ ρ
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def extend : EndG ρ →+* Module.End K (K ⊗[k] V) :=
  (Module.End.baseChangeHom k K V).toRingHom.comp (forget ρ)

theorem extend_at (f : EndG ρ) :
    extend K ρ f = (Smith.underlying ρ ρ f).baseChange K := rfl

theorem extend_scalar (a : k) :
    extend K ρ (a • (1 : EndG ρ)) = algebraMap k K a • (1 : Module.End K (K ⊗[k] V)) := by
  change (a • (1 : Module.End k V)).baseChange K = _
  rw [LinearMap.baseChange_smul,LinearMap.baseChange_one]
  apply LinearMap.ext
  intro x
  rw [LinearMap.smul_apply,LinearMap.smul_apply,IsScalarTower.algebraMap_smul K]

theorem extend_intertwiner (u : Module.End k V) (hu : u ∈ MapLift.hom ρ ρ) :
    extend K ρ (LocalSplit.endMap ρ u hu) = u.baseChange K := rfl

end
end CommutingLifts.LieVertices.AbsoluteSplit
