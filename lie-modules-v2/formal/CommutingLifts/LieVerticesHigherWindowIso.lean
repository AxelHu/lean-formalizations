module

public import CommutingLifts.LieVerticesHigherFibre

/-!
# Degreewise isomorphisms and the first two rows
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

def windowIso {X Y : Window R}
    (l : X.left ≃ₗ[R] Y.left) (m : X.mid ≃ₗ[R] Y.mid) (r : X.right ≃ₗ[R] Y.right)
    (hl : ∀ x, m (X.u x) = Y.u (l x)) (hr : ∀ x, r (X.d x) = Y.d (m x)) :
    X.H ≃ₗ[R] Y.H := by
  refine X.byMap Y m.toLinearMap ?_ ?_ ?_
  · intro x hx
    exact (hr x).symm.trans ((congrArg r hx).trans (map_zero _))
  · intro y hy
    obtain ⟨x,rfl⟩ := m.surjective y
    exact ⟨x,0,r.injective ((hr x).trans (hy.trans (map_zero _).symm)),by simp⟩
  intro x _
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨u,rfl⟩ := l.surjective z
    exact ⟨u,m.injective ((hl u).trans hz)⟩
  rintro ⟨u,rfl⟩
  exact ⟨l u,(hl u).symm⟩

namespace Tensor

variable (C : Model R G)

def pieces (n : ℕ) :
    Tot C (n+1) A ≃ₗ[R] ((Row C (n+1) A × Row C n A) × Tot C n.pred A) where
  toFun x := ((front x,(cut C n (back x)).1),(cut C n (back x)).2)
  invFun y := join (y.1.1,(cut C n).symm (y.1.2,y.2))
  left_inv x := by
    apply Tensor.split
    · rfl
    rw [back_join]
    exact (cut C n).symm_apply_apply _
  right_inv y := by
    simp only [front_join,back_join,LinearEquiv.apply_symm_apply]
  map_add' x y := by simp only [map_add]; rfl
  map_smul' r x := by simp only [map_smul,RingHom.id_apply]; rfl

variable (ρ : Rep R G A) (p : R)

theorem pieces_step (n : ℕ) (x : Tot C (n+1) A) :
    pieces C (n+1) (diff C (scalar ρ p) (n+1) true x) =
      ((C.d ρ (n+1) (front x),p • front x - C.d ρ n (cut C n (back x)).1),
       before C (scalar ρ p) n true (cut C n (back x)).2) := by
  let y := diff C (scalar ρ p) (n+1) true x
  change ((front y,front (back y)),back (back y)) = _
  unfold y
  rw [d_front,d_back,post_scalar,map_sub,front_head,full_front,map_sub,back_head]
  change ((_,_), 0 - back (diff C (scalar ρ p) n false (back x))) = _
  rw [d_zero_side,zero_sub,neg_neg]

end Tensor

end
end CommutingLifts.LieVertices.Higher
