module
public import CommutingLifts.LieVerticesBoxAction

/-!
# Equivariance of the tensor product description on actual homology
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

open scoped TensorProduct

omit [DecidableEq X] [DecidableEq Y] in
theorem rotate_pure (g : G) (x : X → K) (y : Y → K) :
    rotate g (pure x y) = pure (rotate g x) (rotate g y) := by
  funext ⟨i,j⟩
  obtain ⟨k,rfl⟩ := (toPerm g : Equiv.Perm X).surjective i
  obtain ⟨l,rfl⟩ := (toPerm g : Equiv.Perm Y).surjective j
  change Move.forward K (toPerm g) (pure x y) (toPerm g (k,l)) =
    pure (Move.forward K (toPerm g) x) (Move.forward K (toPerm g) y) (toPerm g k,toPerm g l)
  rw [Move.at_image,at_pair,at_pair,Move.at_image,Move.at_image]

theorem product_action {n m : ℤ} (ca : a.At ⊥ n) (cb : b.At ⊥ m) :
    ∃ t : a.H ⊗[K] b.H ≃ₗ[K] (a.prod b).H,
    ∀ g : G, ∀ x y, (a.prod b).rep g (t (x ⊗ₜ[K] y)) = t (a.rep g x ⊗ₜ[K] b.rep g y) := by
  obtain ⟨s⟩ := Retraction.exists_retraction (lin_sq a.square)
  obtain ⟨r⟩ := Retraction.exists_retraction (lin_sq b.square)
  obtain ⟨z⟩ := Retraction.exists_retraction (lin_sq (a.prod b).square)
  obtain ⟨t₀,ht₀⟩ := kunneth s r z a.step (a.at_bot ca) b.step (b.at_bot cb)
  let t : a.H ⊗[K] b.H ≃ₗ[K] (a.prod b).H := t₀
  have ht : ∀ v y, lin a.d v = 0 → lin b.d y = 0 →
      t (s.π v ⊗ₜ[K] r.π y) = z.π (pure v y) := ht₀
  refine ⟨t,?_⟩
  intro g x y
  have h : ∀ v u, lin a.d v = 0 → lin b.d u = 0 →
      (a.prod b).rep g (t (s.π v ⊗ₜ[K] r.π u)) =
      t (a.rep g (s.π v) ⊗ₜ[K] b.rep g (r.π u)) := by
    intro v u hv hu
    have cc : lin (a.prod b).d (pure v u) = 0 := cycle a.w hv hu
    rw [ht v u hv hu,(a.prod b).move z g _ cc,a.move s _ _ hv,b.move r _ _ hu,
      ht _ _ (a.closes g _ hv) (b.closes g _ hu),rotate_pure]
  simpa only [s.retract,r.retract] using! h (s.ι x) (r.ι y) (s.closed _) (r.closed _)

end Box.System

end LieVertices

end
end CommutingLifts
