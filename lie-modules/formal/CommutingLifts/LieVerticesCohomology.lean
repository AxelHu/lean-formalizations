module
public import CommutingLifts.LieVerticesCocycleTransfer

/-!
# Cohomology in a fixed degree and comparison of cochain complexes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Cohomology

structure Space (R : Type) [CommRing R] where
  carrier : Type
  [add : AddCommGroup carrier]
  [scalars : Module R carrier]

attribute [instance] Space.add Space.scalars

variable {R : Type} [CommRing R]

instance : CoeSort (Space R) Type := ⟨Space.carrier⟩

abbrev box (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    Space R := ⟨M⟩

/-- A cochain window in degrees i-1, i and i+1. -/
structure Window (R : Type) [CommRing R] where
  left : Space R
  mid : Space R
  right : Space R
  u : left →ₗ[R] mid
  d : mid →ₗ[R] right
  dd : ∀ x, d (u x) = 0

namespace Window

variable (A : Window R)

abbrev cycles := LinearMap.ker A.d

def boundaries : Submodule R A.cycles :=
  (LinearMap.range A.u).comap A.cycles.subtype

abbrev H := A.cycles ⧸ A.boundaries

def proj : A.cycles →ₗ[R] A.H := A.boundaries.mkQ

theorem rep (a : A.H) : ∃ x : A.cycles, A.proj x = a :=
  Submodule.Quotient.mk_surjective _ a

theorem exact_iff (x : A.cycles) : A.proj x = 0 ↔ ∃ y, A.u y = x.val :=
  Submodule.Quotient.mk_eq_zero A.boundaries

variable {N : Type} [AddCommGroup N] [Module R N]

def compare (f : A.cycles →ₗ[R] N) (hs : Function.Surjective f)
    (hk : ∀ x, f x = 0 ↔ ∃ y, A.u y = x.val) : A.H ≃ₗ[R] N :=
  let g := A.boundaries.liftQ f (fun x hx => (hk x).mpr hx)
  LinearEquiv.ofBijective g (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro a ha
      obtain ⟨x,rfl⟩ := A.rep a
      exact (A.exact_iff x).mpr ((hk x).mp ha)
    · intro y
      obtain ⟨x,rfl⟩ := hs y
      exact ⟨A.proj x,rfl⟩)

variable (B : Window R)

/-- Compare by an actual map in the central degree. -/
def byMap (f : A.mid →ₗ[R] B.mid)
    (hc : ∀ x, A.d x = 0 → B.d (f x) = 0)
    (hs : ∀ y, B.d y = 0 → ∃ x z, A.d x = 0 ∧ f x + B.u z = y)
    (hk : ∀ x, A.d x = 0 → ((∃ y, B.u y = f x) ↔ ∃ y, A.u y = x)) :
    A.H ≃ₗ[R] B.H :=
  let t : A.cycles →ₗ[R] B.cycles :=
    (f.comp A.cycles.subtype).codRestrict B.cycles fun x => hc x.val x.property
  A.compare (B.proj.comp t) (by
    intro b
    obtain ⟨y,rfl⟩ := B.rep b
    obtain ⟨x,z,hx,hz⟩ := hs y.val y.property
    refine ⟨⟨x,hx⟩, ?_⟩
    apply Eq.symm
    change B.proj y = B.proj (t ⟨x,hx⟩)
    rw [← sub_eq_zero, ← map_sub, B.exact_iff]
    exact ⟨z, by change B.u z = y.val - f x; rw [← hz, add_sub_cancel_left]⟩)
    (fun x => (B.exact_iff (t x)).trans (hk x.val x.property))

def prod : Window R where
  left := box R (A.left × B.left)
  mid := box R (A.mid × B.mid)
  right := box R (A.right × B.right)
  u := A.u.prodMap B.u
  d := A.d.prodMap B.d
  dd x := Prod.ext (A.dd x.1) (B.dd x.2)

def prodIso : (A.prod B).H ≃ₗ[R] A.H × B.H :=
  let p : (A.prod B).cycles →ₗ[R] A.cycles := {
    toFun := fun x => ⟨x.val.1, congrArg Prod.fst (show (A.prod B).d x.val = 0 from x.property)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let q : (A.prod B).cycles →ₗ[R] B.cycles := {
    toFun := fun x => ⟨x.val.2, congrArg Prod.snd (show (A.prod B).d x.val = 0 from x.property)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  (A.prod B).compare ((A.proj.comp p).prod (B.proj.comp q)) (by
    rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := A.rep a
    obtain ⟨y,rfl⟩ := B.rep b
    exact ⟨⟨(x.val,y.val),Prod.ext x.property y.property⟩,rfl⟩) (by
    intro x
    change (A.proj (p x),B.proj (q x)) = (0,0) ↔ _
    rw [Prod.mk.injEq, A.exact_iff, B.exact_iff]
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨(a,b),Prod.ext ha hb⟩
    · rintro ⟨y,hy⟩
      exact ⟨⟨y.1,congrArg Prod.fst hy⟩,⟨y.2,congrArg Prod.snd hy⟩⟩)

variable {I : Type} (C : I → Window R)

def family : Window R where
  left := box R (∀ i, (C i).left)
  mid := box R (∀ i, (C i).mid)
  right := box R (∀ i, (C i).right)
  u := {
    toFun x i := (C i).u (x i)
    map_add' _ _ := funext fun i => map_add (C i).u _ _
    map_smul' _ _ := funext fun i => map_smul (C i).u _ _ }
  d := {
    toFun x i := (C i).d (x i)
    map_add' _ _ := funext fun i => map_add (C i).d _ _
    map_smul' _ _ := funext fun i => map_smul (C i).d _ _ }
  dd x := funext fun i => (C i).dd (x i)

def familyIso : (family C).H ≃ₗ[R] (∀ i, (C i).H) :=
  let projAt (i : I) : (family C).cycles →ₗ[R] (C i).cycles := {
    toFun x := ⟨x.val i, congrFun (show (family C).d x.val = 0 from x.property) i⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let f : (family C).cycles →ₗ[R] (∀ i, (C i).H) :=
    LinearMap.pi fun i => (C i).proj.comp (projAt i)
  (family C).compare f (by
    intro y
    choose x hx using fun i => (C i).rep (y i)
    exact ⟨⟨fun i => (x i).val, funext fun i => (x i).property⟩, funext hx⟩) (by
    intro x
    constructor
    · intro h
      choose y hy using fun i => ((C i).exact_iff (projAt i x)).mp (congrFun h i)
      exact ⟨y,funext hy⟩
    · rintro ⟨y,hy⟩
      exact funext fun i => ((C i).exact_iff (projAt i x)).mpr ⟨y i,congrFun hy i⟩)

end Window
end Cohomology

end LieVertices

end
end CommutingLifts
