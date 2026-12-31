module
public import CommutingLifts.LieVerticesBoxLine
public import CommutingLifts.LieVerticesSource

/-!
# Retracts on group-algebra modules from equivariant chain maps
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Box.System
variable {G X Y K : Type} [Group G] [MulAction G X] [MulAction G Y] [Field K]
  [Fintype X] [Fintype Y] (a : System G K X) (b : System G K Y)
  [DecidableEq X] [DecidableEq Y]

/-- Equivariant chain map. -/
structure Arrow (a : System G K X) (b : System G K Y) where
  f : (X → K) →ₗ[K] (Y → K)
  comm : ∀ x, b.d *ᵥ f x = f (a.d *ᵥ x)
  natural : ∀ (g : G) x, f (rotate g x) = rotate g (f x)

variable {a b}
namespace Arrow

variable (f : Arrow a b) (s : Retraction (lin a.d)) (r : Retraction (lin b.d))

theorem cycle {x : X → K} (hx : lin a.d x = 0) : lin b.d (f.f x) = 0 :=
  (f.comm x).trans ((congrArg f.f hx).trans (map_zero _))

def descend : a.H →ₗ[K] b.H := r.π.comp (f.f.comp s.ι)

theorem at_cycle {x : X → K} (hx : lin a.d x = 0) :
    f.descend s r (s.π x) = r.π (f.f x) := by
  apply Box.restore s (r.π.comp f.f) _ hx
  intro v
  rw [LinearMap.comp_apply]
  change r.π (f.f (a.d *ᵥ v)) = 0
  rw [← f.comm]
  exact r.kills _

theorem acts (g : G) (v : a.H) :
    f.descend s r (a.rep g v) = b.rep g (f.descend s r v) := by
  have h (x : X → K) (hx : lin a.d x = 0) :
      f.descend s r (a.rep g (s.π x)) = b.rep g (f.descend s r (s.π x)) := by
    rw [a.move s _ _ hx,f.at_cycle s r (a.closes g _ hx),f.at_cycle s r hx,
      b.move r _ _ (f.cycle hx),f.natural]
  simpa only [s.retract] using h (s.ι v) (s.closed _)

def hom : a.space →ₗ[MonoidAlgebra K G] b.space :=
  let t := b.rep.asModuleEquiv.symm.toLinearMap.comp
    ((f.descend s r).comp a.rep.asModuleEquiv.toLinearMap)
  { t.toAddMonoidHom with
    map_smul' := linear_of_generators t (by
      intro g x
      change b.rep.asModuleEquiv.symm (f.descend s r
        (a.rep.asModuleEquiv (MonoidAlgebra.of K G g • x))) =
        MonoidAlgebra.of K G g • b.rep.asModuleEquiv.symm
          (f.descend s r (a.rep.asModuleEquiv x))
      rw [← Representation.asModuleEquiv_symm_map_rho,← f.acts s r]
      have h := a.rep.asModuleEquiv_symm_map_rho g (a.rep.asModuleEquiv x)
      rw [LinearEquiv.symm_apply_apply] at h
      rw [← h,LinearEquiv.apply_symm_apply]) }

theorem pair (g : Arrow b a) (hf : ∀ v, g.f (f.f v) = v) :
    Nonempty (Retract (MonoidAlgebra K G) b.space a.space) := by
  obtain ⟨s⟩ := Retraction.exists_retraction (lin_sq a.square)
  obtain ⟨r⟩ := Retraction.exists_retraction (lin_sq b.square)
  refine ⟨f.hom s r,g.hom r s,?_⟩
  intro x
  change a.rep.asModuleEquiv.symm (g.descend r s (b.rep.asModuleEquiv
    (b.rep.asModuleEquiv.symm (f.descend s r (a.rep.asModuleEquiv x))))) = x
  rw [LinearEquiv.apply_symm_apply]
  have h (y : a.H) : g.descend r s (f.descend s r y) = y := by
    change g.descend r s (r.π (f.f (s.ι y))) = y
    rw [g.at_cycle r s (f.cycle (s.closed _)),hf,s.retract]
  rw [h,LinearEquiv.symm_apply_apply]

end Arrow
end Box.System

end LieVertices

end
end CommutingLifts
