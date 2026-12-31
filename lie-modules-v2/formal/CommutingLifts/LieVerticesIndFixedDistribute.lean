module

public import CommutingLifts.LieVerticesIndFixedAction

/-!
# Inducing an equivariant family of coordinates pointwise
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G A I : Type} [CommRing R] [Group G] {V : Subgroup G}
    [AddCommGroup A] [Module R A] {σ : Representation R V A}
    {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {τ : ∀ i, Representation R V (M i)} (D : Higher.Components σ τ)

def project (x : induced σ) (i : I) : induced (τ i) :=
  ⟨fun g => D.e (x.val g) i,by
    intro v g
    change D.e (x.val (v.val*g)) i = _
    rw [x.property]
    exact D.move v _ i⟩

def combine (x : ∀ i, induced (τ i)) : induced σ :=
  ⟨fun g => D.e.symm (fun i => (x i).val g),by
    intro v g
    apply D.e.injective
    change D.e (D.e.symm (fun i => (x i).val (v.val*g))) =
      D.e (σ v (D.e.symm (fun i => (x i).val g)))
    funext i
    rw [D.move,D.e.apply_symm_apply,D.e.apply_symm_apply]
    exact (x i).property v g⟩

def distribute : Higher.Components (act σ) (fun i => act (τ i)) where
  e := {
    toFun := project D
    invFun := combine D
    left_inv x := Subtype.ext (funext fun g => D.e.symm_apply_apply (x.val g))
    right_inv x := funext fun i => Subtype.ext
      (funext fun g => congrFun (D.e.apply_symm_apply (fun j => (x j).val g)) i)
    map_add' x y := funext fun i => Subtype.ext
      (funext fun g => congrFun (map_add D.e (x.val g) (y.val g)) i)
    map_smul' r x := funext fun i => Subtype.ext
      (funext fun g => congrFun (map_smul D.e r (x.val g)) i) }
  move _ _ _ := rfl

@[simp] theorem distribute_apply (x : induced σ) (i : I) (g : G) :
    ((distribute D).e x i).val g = D.e (x.val g) i := rfl

end
end CommutingLifts.LieVertices.IndFixed
