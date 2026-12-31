module
public import CommutingLifts.LieVerticesMarksRows

/-!
# Nested restriction of a system, its degrees and all its local spaces
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction
namespace Box.System

variable {G X K : Type} [Group G] [Field K] [Fintype X] [MulAction G X]
    (a : System G K X) {T : Subgroup G}

def cut (T : Subgroup G) : System T K X where
  d := a.d
  w := a.w
  hw g := a.hw g.val
  hd g := a.hd g.val
  square := a.square
  step := a.step

theorem cut_rep [DecidableEq X] (T : Subgroup G) : Nonempty (Restriction K T a.space (a.cut T).space) := by
  let b := a.cut T
  refine ⟨b.rep.asModuleEquiv.trans a.rep.asModuleEquiv.symm,?_⟩
  intro g x
  change a.rep.asModuleEquiv.symm (b.rep.asModuleEquiv (MonoidAlgebra.of K T g • x)) = _
  rw [Source.equiv_apply]
  exact a.rep.asModuleEquiv_symm_map_rho g.val (b.rep.asModuleEquiv x)

def cut_fixed (V : Subgroup T) :
    fixedPoints (V.map T.subtype) X ≃ fixedPoints V X where
  toFun x := ⟨x.val,fun g => x.property (Marks.flat V g)⟩
  invFun x := ⟨x.val,by
    intro g
    obtain ⟨g,rfl⟩ := (Marks.flat V).surjective g
    exact x.property g⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq X]

theorem at_cut (V : Subgroup T) {n : ℤ} (h : a.At (V.map T.subtype) n) :
    (a.cut T).At V n :=
  Box.relabel (cut_fixed V) (fun _ _ => rfl) (fun _ => rfl) h

def cut_space (V : Subgroup T) :
    Differential.Homology (lin (restriction (V.map T.subtype) a.d)) ≃ₗ[K]
      Differential.Homology (lin (restriction V (a.cut T).d)) :=
  Move.hom (d := restriction (V.map T.subtype) a.d)
    (e := restriction V (a.cut T).d) (cut_fixed V) (fun _ _ => rfl)

end Box.System

end LieVertices

end
end CommutingLifts
