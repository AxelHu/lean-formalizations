module
public import CommutingLifts.LieVerticesLocalInjection
public import CommutingLifts.LieVerticesLocalUnique

/-!
# Induced maps on homology, with functoriality on arbitrary rectangular chain maps
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential
namespace ChainPass

variable {K U V W : Type} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {d : End K U} {e : End K V} {a : End K W}
    {f : U →ₗ[K] V} {g : V →ₗ[K] W}

def Chain (d : End K U) (e : End K V) (f : U →ₗ[K] V) := ∀ x, e (f x) = f (d x)

def restrict (h : Chain d e f) : LinearMap.ker d →ₗ[K] LinearMap.ker e :=
  (f.comp (LinearMap.ker d).subtype).codRestrict _ fun x => by
    change e (f x.val) = 0
    rw [h,show d x.val = 0 from x.property,map_zero]

def push (h : Chain d e f) : Homology d →ₗ[K] Homology e :=
  Submodule.mapQ _ _ (restrict h) (by
    intro x hx
    obtain ⟨y,hy⟩ := (show x.val ∈ LinearMap.range d from hx)
    exact (show f x.val ∈ LinearMap.range e from ⟨f y,by rw [h,hy]⟩))

theorem at_cycle (h : Chain d e f) (x : LinearMap.ker d) :
    push h ((boundaries d).mkQ x) = (boundaries e).mkQ (restrict h x) := rfl

theorem factor (hf : Chain d e f) (hg : Chain e a g) {k : U →ₗ[K] W} (hk : Chain d a k)
    (he : ∀ x, g (f x) = k x) (x : Homology d) :
    push hg (push hf x) = push hk x := by
  obtain ⟨v,rfl⟩ := (boundaries d).mkQ_surjective x
  exact congrArg (boundaries a).mkQ (Subtype.ext (he v.val))

theorem square {Z : Type} [AddCommGroup Z] [Module K Z]
    {b : End K Z} {t : U →ₗ[K] Z} {s : Z →ₗ[K] W}
    (hf : Chain d e f) (hg : Chain e a g) (ht : Chain d b t) (hs : Chain b a s)
    (he : ∀ x, g (f x) = s (t x)) (x : Homology d) :
    push hg (push hf x) = push hs (push ht x) := by
  obtain ⟨v,rfl⟩ := (boundaries d).mkQ_surjective x
  exact congrArg (boundaries a).mkQ (Subtype.ext (he v.val))

theorem retract {r : V →ₗ[K] U} (hf : Chain d e f) (hr : Chain e d r)
    (he : ∀ x, r (f x) = x) (x : Homology d) : push hr (push hf x) = x := by
  obtain ⟨v,rfl⟩ := (boundaries d).mkQ_surjective x
  exact congrArg (boundaries d).mkQ (Subtype.ext (he v.val))

theorem inverse {u : U ≃ₗ[K] V} (h : Chain d e u.toLinearMap) :
    Chain e d u.symm.toLinearMap := by
  intro x
  apply u.injective
  change u (d (u.symm x)) = u (u.symm (e x))
  rw [← show e (u (u.symm x)) = u (d (u.symm x)) from h _,u.apply_symm_apply,u.apply_symm_apply]

def equiv {u : U ≃ₗ[K] V} (h : Chain d e u.toLinearMap) : Homology d ≃ₗ[K] Homology e where
  toLinearMap := push h
  invFun := push (inverse h)
  left_inv := retract h (inverse h) u.symm_apply_apply
  right_inv := retract (inverse h) h u.apply_symm_apply

variable {G : Type} [Group G] {ρ : Representation K G U}
    (hρ : ∀ g : G, Chain d d (ρ g))

def rep (hρ : ∀ g : G, Chain d d (ρ g)) : Representation K G (Homology d) where
  toFun g := push (hρ g)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (boundaries d).mkQ_surjective x
    apply congrArg (boundaries d).mkQ
    exact Subtype.ext (by change ρ 1 v.val = v.val; rw [map_one,one_apply_eq_self])
  map_mul' g t := by
    apply LinearMap.ext
    intro x
    exact (factor (hρ t) (hρ g) (hρ (g*t))
      (fun v => by rw [map_mul,mul_apply_eq_comp]) x).symm

end ChainPass

end LieVertices

end
end CommutingLifts
