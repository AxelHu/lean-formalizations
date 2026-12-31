module

public import CommutingLifts.LieVerticesHigherMonomial

/-!
# The actual tensor product as a system of fibres
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]
    {X : Type} [MulAction G X]

open MulAction Norms
open TensorProduct

namespace Monomial

variable {τ : Rep R G M} (b : Monomial τ X)

variable [Fintype X]

def coords (A : Type) [AddCommGroup A] [Module R A] : A ⊗[R] M ≃ₗ[R] (X → A) :=
  (TensorProduct.congr (LinearEquiv.refl R A) b.basis.equivFun).trans
    (TensorProduct.piScalarRight R R A X)

theorem coords_pure (x : X) (v : A) (u : M) :
    b.coords A (v ⊗ₜ[R] u) x = b.basis.equivFun u x • v := by
  rw [coords,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
    TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]
  rfl

variable (ρ : Rep R G A)

theorem coords_move (g : G) (x : X) (v : A ⊗[R] M) :
    b.coords A (ρ.tprod τ g v) (g • x) = (b.c g x : R) • ρ g (b.coords A v x) := by
  induction v using TensorProduct.inductionOn with
  | tmul v u =>
    rw [Representation.tprod_apply,TensorProduct.map_tmul,b.coords_pure,
      b.coords_pure,b.coordinate,map_smul,mul_smul]
  | add v w hv hw => rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,hv,hw,map_add,smul_add]

def fibres : Fibres (ρ.tprod τ)
    (fun x : X => twistBy (Norms.sub ρ (stabilizer G x)) (b.character x)) where
  e := b.coords A
  depends g x v w h := by rw [b.coords_move,b.coords_move,h]
  stable x h v := by
    have he := b.coords_move ρ h.val x v
    rw [mem_stabilizer_iff.mp h.property] at he
    rw [twist_apply]
    exact he

end Monomial

end
end CommutingLifts.LieVertices.Higher
