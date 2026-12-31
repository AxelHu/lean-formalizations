module
public import CommutingLifts.LieVerticesBundleSystem

/-!
# Equivariance of the decomposition over all cosets
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Bundle

variable {G X K : Type} [Group G] {P V : Subgroup G} [Field K] [Fintype G]
    [Fintype X] [MulAction P X] (a : Box.System P K X) [DecidableEq X]
open Box.System

omit [Fintype G] [DecidableEq X] in
theorem get_rotate (g : G) (i : G ⧸ P) (v : Cell P X → K) :
    (big a).get (g • i) (rotate g v) = rotate (twist g i) ((big a).get i v) := by
  funext x
  obtain ⟨y,rfl⟩ := (toPerm (twist g i) : Equiv.Perm X).surjective x
  change Move.forward K (toPerm g) v (toPerm g (Cell.mk i y)) =
    Move.forward K (toPerm (twist g i)) ((big a).get i v) (toPerm (twist g i) y)
  rw [Move.at_image,Move.at_image]
  rfl

/-- Coset coordinates with the induced group action. -/
theorem read :
    ∃ e : (induced a).H ≃ₗ[K] (G ⧸ P → a.H),
      ∀ (g : G) i x, e ((induced a).rep g x) (g • i) = a.rep (twist g i) (e x i) := by
  obtain ⟨r⟩ := Retraction.exists_retraction (lin_sq (induced a).square)
  obtain ⟨s⟩ := Retraction.exists_retraction (lin_sq a.square)
  refine ⟨(big a).decompose r (fun _ => s),?_⟩
  intro g i x
  have action (v : Cell P X → K) (hv : lin (induced a).d v = 0) :
      (big a).project r (fun _ => s) ((induced a).rep g (r.π v)) (g • i) =
      a.rep (twist g i) ((big a).project r (fun _ => s) (r.π v) i) := by
    rw [(induced a).move r g v hv]
    erw [(big a).evaluate r (fun _ => s) (g • i) ((induced a).closes g _ hv),
      (big a).evaluate r (fun _ => s) i hv,a.move s (twist g i) _ ((big a).cycle.mp hv i),get_rotate]
  have h := action _ (r.closed x)
  rw [r.retract] at h
  exact h

theorem read_module : ∃ e : (induced a).space ≃ₗ[K] (G ⧸ P → a.space),
    ∀ (g : G) (i : G ⧸ P) (x : (induced a).space),
      e (MonoidAlgebra.of K G g • x) (g • i) = MonoidAlgebra.of K P (twist g i) • e x i := by
  obtain ⟨t,ht⟩ := read a
  let e := ((induced a).rep.asModuleEquiv.trans t).trans
    (LinearEquiv.piCongrRight fun _ => a.rep.asModuleEquiv.symm)
  refine ⟨e,?_⟩
  intro g i x
  let f := (induced a).rep.asModuleEquiv
  change a.rep.asModuleEquiv.symm (t (f (MonoidAlgebra.of K G g • x)) (g • i)) =
    MonoidAlgebra.of K P (twist g i) • a.rep.asModuleEquiv.symm (t (f x) i)
  have hg := (induced a).rep.asModuleEquiv_symm_map_rho g (f x)
  change f.symm ((induced a).rep g (f x)) = MonoidAlgebra.of K G g • f.symm (f x) at hg
  rw [LinearEquiv.symm_apply_apply] at hg
  rw [← hg,LinearEquiv.apply_symm_apply,ht]
  exact a.rep.asModuleEquiv_symm_map_rho _ _

end Bundle

end LieVertices

end
end CommutingLifts
