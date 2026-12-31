module

public import CommutingLifts.LieVerticesAffineRegularCosets

/-!
# Homogeneous transformations and the stabilizer in the next chart
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module Submodule OrderDual Relative.Primal

variable {K V W U : Type} [Field K] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module K V] [Module K W] [Module K U]

namespace Chart

/-- A lift of the general linear action through a homogeneous quotient.
The initial chart uses the diagonal action on the ambient vector space. -/
structure Action (s : Chart K W V) where
  lift : (V ≃ₗ[K] V) →* (W ≃ₗ[K] W)
  fixed (g : V ≃ₗ[K] V) (x : W) : s.time (lift g x) = s.time x
  linear (g : V ≃ₗ[K] V) (x : W) : s.space (lift g x) = g (s.space x)

namespace Action

variable {s : Chart K W V} (A : Action s)

def shrink (e : V ≃ₗ[K] K × U) : Action (s.child e) where
  lift := A.lift.comp (stabilizer e)
  fixed d x := by
    change (e (s.space (A.lift (bridge e e d) x))).1 = (e (s.space x)).1
    rw [A.linear,bridge_at]
  linear d x := by
    change (e (s.space (A.lift (bridge e e d) x))).2 = d (e (s.space x)).2
    rw [A.linear,bridge_at]

variable [FiniteDimensional K W]

def move (g : V ≃ₗ[K] V) : Move (Space K W) where
  e := (Submodule.orderIsoMapComap (A.lift g)).dual
  rank := Primal.dim_map _

theorem move_at (g : V ≃ₗ[K] V) {x y : Space K W}
    (h : ∀ w, w ∈ ofDual x ↔ A.lift g w ∈ ofDual y) :
    (A.move g).e x = y := by
  change toDual ((ofDual x).map (A.lift g).toLinearMap) = y
  apply ofDual.injective
  ext w
  obtain ⟨v,rfl⟩ := (A.lift g).surjective w
  change A.lift g v ∈ (ofDual x).map (A.lift g).toLinearMap ↔ _
  rw [← h v,Submodule.mem_map]
  refine ⟨?_,fun hv => ⟨v,hv,rfl⟩⟩
  rintro ⟨u,hu,he⟩
  exact (A.lift g).injective he ▸ hu

theorem high (g : V ≃ₗ[K] V) : (A.move g).e s.E = s.E := by
  apply A.move_at
  intro w
  change s.q w = 0 ↔ s.q (A.lift g w) = 0
  rw [Prod.ext_iff,Prod.ext_iff]
  change s.time w = 0 ∧ s.space w = 0 ↔ s.time (A.lift g w) = 0 ∧ s.space (A.lift g w) = 0
  rw [A.fixed,A.linear,map_eq_zero_iff g g.injective]

theorem middle (g : V ≃ₗ[K] V) : (A.move g).e s.H = s.H := by
  apply A.move_at
  intro w
  change s.space w = 0 ↔ s.space (A.lift g w) = 0
  rw [A.linear,map_eq_zero_iff g g.injective]

theorem base (g : V ≃ₗ[K] V) : (A.move g).e s.Y = s.Y := by
  apply A.move_at
  intro w
  change s.time w = 0 ↔ s.time (A.lift g w) = 0
  rw [A.fixed]

variable [FiniteDimensional K U]

theorem row_move (e f : V ≃ₗ[K] K × U) (d : U ≃ₗ[K] U) :
    (A.move (bridge e f d)).e (s.pair e).1.val = (s.pair f).1.val := by
  apply A.move_at
  intro w
  change w ∈ ofDual (s.hyperplane e) ↔ A.lift (bridge e f d) w ∈ ofDual (s.hyperplane f)
  rw [s.mem_plane,s.mem_plane,A.fixed,A.linear,bridge_at]

theorem col_move (e f : V ≃ₗ[K] K × U) (d : U ≃ₗ[K] U) :
    (A.move (bridge e f d)).e (s.pair e).2.val = (s.pair f).2.val := by
  apply A.move_at
  intro w
  change w ∈ ofDual (s.child e).H ↔ A.lift (bridge e f d) w ∈ ofDual (s.child f).H
  rw [s.mem_axis,s.mem_axis,A.linear,bridge_at,map_eq_zero_iff d d.injective]

end Action
end Chart

end
end CommutingLifts.LieVertices.AffineRegular
