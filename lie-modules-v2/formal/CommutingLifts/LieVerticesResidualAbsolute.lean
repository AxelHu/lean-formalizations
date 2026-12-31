module
public import CommutingLifts.LieVerticesResidualLie

/-!
# Absolute indecomposability of the individual global summands for arbitrary field extensions.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin
namespace Residual

variable {K : Type} [Field K] {n : ℕ} (p : ℕ) [Fact p.Prime] [CharP K p]
    {V : Type} [AddCommGroup V] [Module K V] (L : Type) [Field L] [Algebra K L]
    (ρ : Representation K (Sn n) V)
    (hn : 1 ≤ n) (r : Retract (GroupRing K n) (lie K n) ρ.asModule)
    (hi : Indecomposable (GroupRing K n) ρ.asModule)

include r in
theorem finite : Module.Finite K V := by
  let _ := lie_finite K n
  have hm : Module.Finite K ρ.asModule := Module.Finite.of_injective
    (r.i.restrictScalars K) (Function.LeftInverse.injective (g := r.r) r.left)
  exact Module.Finite.equiv ρ.asModuleEquiv

include p hn r hi in
theorem absolute :
    Indecomposable (MonoidAlgebra L (Sn n)) (CycleCount.baseRep L ρ).asModule := by
  let _ := finite ρ r
  exact AbsoluteSplit.indecomposable L ρ hi (from_lie p hn r hi)

include p hn r hi in
theorem scalar_nilpotent (f : End L (TensorProduct K L V))
    (hf : f ∈ MapLift.hom (CycleCount.baseRep L ρ) (CycleCount.baseRep L ρ)) :
    ∃ a : L, IsNilpotent (f - a • 1) := by
  let _ := finite ρ r
  exact AbsoluteSplit.scalar_nilpotent L ρ hi (from_lie p hn r hi) f hf

include p hi in
theorem projective_absolute [Module.Finite K V] (hp : Module.Projective (GroupRing K n) ρ.asModule) :
    Indecomposable (MonoidAlgebra L (Sn n)) (CycleCount.baseRep L ρ).asModule := by
  let _ := Module.Finite.equiv ρ.asModuleEquiv.symm
  exact AbsoluteSplit.indecomposable L ρ hi (symmetric p hi hp)

end Residual

end LieVertices

end
end CommutingLifts
