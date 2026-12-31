module
public import CommutingLifts.LieVerticesDadeKernel

/-!
# The homology of augmentation is its kernel with the usual action
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
open Box.System
namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

variable [DecidableEq X]

variable (r : Retraction (lin (aug X K)))

theorem unchanged (v : X ⊕ Unit → K) (h : lin (aug X K) v = 0) (x : X) :
    r.ι (r.π v) (Sum.inl x) = v (Sum.inl x) := by
  have he := r.homotopy v
  rw [h,map_zero,add_zero] at he
  simpa only [Pi.add_apply,side,add_zero] using congrFun he (Sum.inl x)

def read : Homology (lin (aug X K)) →ₗ[K] omega K X where
  toFun a := ⟨fun i => r.ι a (Sum.inl i), by
    change (∑ i, r.ι a (Sum.inl i)) = 0
    rw [← bottom,r.closed]
    rfl⟩
  map_add' x y := by apply Subtype.ext; funext i; simp
  map_smul' c x := by apply Subtype.ext; funext i; simp

theorem surjective : Function.Surjective (read r) := by
  intro v
  let w : X ⊕ Unit → K := Sum.elim v.val (fun _ => 0)
  have hw : lin (aug X K) w = 0 := by
    funext i
    rcases i with i|⟨⟩
    · exact side w i
    · rw [bottom]
      exact v.property
  exact ⟨r.π w,Subtype.ext (funext (unchanged r w hw))⟩

theorem injective [Nonempty X] : Function.Injective (read r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨x⟩ := ‹Nonempty X›
  let w : X ⊕ Unit → K := Pi.single (Sum.inl x) (r.ι a (Sum.inr ()))
  have hw : lin (aug X K) w = r.ι a := by
    funext j
    rcases j with j|⟨⟩
    · exact (side w j).trans (congrFun (congrArg Subtype.val ha) j).symm
    · rw [bottom]
      simp [w,Pi.single_apply]
  let z : LinearMap.ker (lin (aug X K)) := ⟨_,r.closed a⟩
  exact (r.retract a).symm.trans ((r.descends z).trans ((Retraction.kernel_mk z).mpr ⟨w,hw⟩))

omit [Fintype X] [DecidableEq X] in
theorem rotate_apply (g : G) (v : X → K) (x : X) :
    Box.System.rotate g v x = v (g⁻¹ • x) := rfl

theorem actual (G : Type) [Group G] [MulAction G X] (g : G)
    (a : (direct G K X).H) :
    read r ((direct G K X).rep g a) = onKernel G K X g (read r a) := by
  apply Subtype.ext
  funext i
  have hh := (direct G K X).move r g _ (r.closed a)
  have he := (congrArg ((direct G K X).rep g) (r.retract a).symm).trans hh
  rw [he]
  exact unchanged r _ ((direct G K X).closes g _ (r.closed a)) i

end Dade

end LieVertices

end
end CommutingLifts
