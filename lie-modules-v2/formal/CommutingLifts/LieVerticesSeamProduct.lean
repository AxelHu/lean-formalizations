module
public import CommutingLifts.LieVerticesSeamCycles

/-!
# A representative-independent bilinear product on cohomology of adjacent intervals
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags

variable {D : Type} [PartialOrder D] {l m r : D} {K : Type} [Field K]

namespace Cut

variable [Fintype D]

def pair : H K l m →ₗ[K] H K m r →ₗ[K] H K l r where
  toFun f := (sectionH K l r).π.comp
    ((productMap ((sectionH K l m).ι f)).comp (sectionH K m r).ι)
  map_add' f g := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
  map_smul' a f := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply,map_smul,RingHom.id_apply,LinearMap.smul_apply]

def woven (f : Z K l m) (g : Z K m r) : Z K l r := ⟨stitch f.val g.val,closed f g⟩

def rep (v : H K l r) : Z K l r := ⟨(sectionH K l r).ι v,(sectionH K l r).closed _⟩

@[simp]
theorem q_rep (v : H K l r) : q K (rep v) = v :=
  ((sectionH K l r).descends (rep v)).symm.trans ((sectionH K l r).retract v)

theorem equivalent {x y : Z K l r} (h : q K x = q K y) :
    ∃ v, d K l r v = x.val-y.val :=
  (Retraction.kernel_mk (x-y)).mp (show q K (x-y) = 0 by rw [map_sub,h,sub_self])

theorem pair_apply (x : Z K l m) (y : Z K m r) :
    pair (q K x) (q K y) = q K (woven x y) := by
  let a := rep (q K x)
  let b := rep (q K y)
  change (sectionH K l r).π (productMap a.val b.val) = _
  rw [show q K (woven x y) = _ from ((sectionH K l r).descends (woven x y)).symm]
  change _ = (sectionH K l r).π (productMap x.val y.val)
  trans (sectionH K l r).π (productMap x.val b.val)
  · rw [← sub_eq_zero,← map_sub,← LinearMap.sub_apply,← map_sub]
    obtain ⟨u,hu⟩ := equivalent (x := a) (q_rep (q K x))
    rw [← hu]
    exact zero_π _ (left_boundary u b)
  · rw [← sub_eq_zero,← map_sub,← map_sub]
    obtain ⟨v,hv⟩ := equivalent (x := b) (q_rep (q K y))
    rw [← hv]
    exact zero_π _ (right_boundary x v)
end Cut
end Flags

end LieVertices

end
end CommutingLifts
