module
public import CommutingLifts.LieVerticesResidualSimple

/-!
# Passing a unital algebra map to matching idempotent corners.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Residual

variable {R S M U N V : Type} [Ring R] [Ring S]
    [AddCommGroup M] [Module R M] [AddCommGroup U] [Module R U]
    [AddCommGroup N] [Module S N] [AddCommGroup V] [Module S V]
    (s : Retract R M U) (t : Retract S N V)
    (φ : End R M →+* End S N) (he : φ s.proj = t.proj)

include he in
theorem inside (x : End R U) : Inside t.proj (φ (s.push x)) := by
  rw [← he]
  exact ⟨(map_mul φ _ _).symm.trans (congrArg φ (s.inside x).1),
    (map_mul φ _ _).symm.trans (congrArg φ (s.inside x).2)⟩

def cut : End R U →+* End S V where
  toFun x := t.pull (φ (s.push x))
  map_zero' := by
    rw [s.push_zero,map_zero]
    ext x
    exact t.r.map_zero
  map_one' := by
    change t.pull (φ s.proj) = 1
    rw [he]
    exact t.pull_push 1
  map_add' x y := by
    have ha : s.push (x + y) = s.push x + s.push y := by
      ext v
      exact s.i.map_add _ _
    rw [ha,map_add]
    ext v
    exact t.r.map_add _ _
  map_mul' x y := by
    apply t.push_injective
    rw [t.push_mul,t.push_pull _ (inside s t φ he _),t.push_pull _ (inside s t φ he _),
      t.push_pull _ (inside s t φ he _),s.push_mul,map_mul]

variable {K : Type} [Field K] [Algebra K R] [Algebra K S]
    [Module K M] [Module K U] [Module K N] [Module K V]
    [IsScalarTower K R M] [IsScalarTower K R U] [IsScalarTower K S N] [IsScalarTower K S V]

theorem push_scalar (a : K) : s.push (a • 1) = (a • (1 : End R M)) * s.proj := by
  ext x
  exact (s.i.restrictScalars K).map_smul a (s.r x)

theorem cut_scalar (hφ : ∀ a : K, φ (a • 1) = a • 1) (a : K) :
    cut s t φ he (a • 1) = a • 1 := by
  change t.pull (φ (s.push (a • 1))) = _
  rw [push_scalar,map_mul,hφ,he,← push_scalar,t.pull_push]

end Residual

end LieVertices

end
end CommutingLifts
