module
public import CommutingLifts.LieVerticesBundleBlocks

/-!
# Homology of an indexed direct sum and coordinate evaluations on cycles
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Bundle

variable {I Z K : Type} {Y : I → Type} [Field K] [Fintype I] [Fintype Z]
    [∀ i, Fintype (Y i)] {D : Matrix Z Z K} {d : ∀ i, Matrix (Y i) (Y i) K}
namespace Blocks

variable [DecidableEq Z] [∀ i, DecidableEq (Y i)] (a : Blocks D d)
    (r : Retraction (lin D)) (s : ∀ i, Retraction (lin (d i)))

def project : Homology (lin D) →ₗ[K] (∀ i, Homology (lin (d i))) :=
  LinearMap.pi fun i => (s i).π.comp ((a.get i).comp r.ι)

theorem evaluate (i : I) {v : Z → K} (h : lin D v = 0) :
    a.project r s (r.π v) i = (s i).π (a.get i v) := by
  apply Box.restore r ((s i).π.comp (a.get i)) _ h
  intro x
  rw [LinearMap.comp_apply,a.differential]
  exact (s i).kills _

omit [Fintype I] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] in
theorem zero {v : Z → K} (h : lin D v = 0) :
    r.π v = 0 ↔ v ∈ LinearMap.range (lin D) := by
  constructor
  · intro hv
    have e := r.homotopy v
    rw [hv,h,map_zero,map_zero,add_zero,zero_add] at e
    exact ⟨_,e⟩
  · rintro ⟨x,rfl⟩
    exact r.kills x

theorem project_injective : Function.Injective (a.project r s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have h : r.π (r.ι y) = 0 := by
    apply (zero r (r.closed y)).mpr
    apply a.boundary.mpr
    intro i
    exact (zero (s i) (a.cycle.mp (r.closed y) i)).mp (congrFun hy i)
  rwa [r.retract] at h

theorem project_surjective : Function.Surjective (a.project r s) := by
  intro y
  let v := a.join fun i => (s i).ι (y i)
  have z : lin D v = 0 := by
    apply a.cycle.mpr
    intro i
    unfold v
    rw [a.get_join]
    exact (s i).closed _
  refine ⟨r.π v,?_⟩
  funext i
  rw [a.evaluate r s i z]
  unfold v
  rw [a.get_join,(s i).retract]

def decompose : Homology (lin D) ≃ₗ[K] (∀ i, Homology (lin (d i))) :=
  LinearEquiv.ofBijective _ ⟨a.project_injective r s,a.project_surjective r s⟩

end Blocks
end Bundle

end LieVertices

end
end CommutingLifts
