module

public import CommutingLifts.LieVerticesMapLiftLocalBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Unconditional localized models by tensor product
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

open scoped TensorProduct
attribute [local instance] algebraModule

/-- Scalars act through the algebra structure of the first tensor factor. -/
abbrev tensorModel (p : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A] :=
  Zp p ⊗[ℤ] A

/-- The canonical map sending `x` to `1 ⊗ x`. -/
def tensor (p : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A] :
    A →ₗ[ℤ] tensorModel p A :=
  (TensorProduct.mk ℤ (Zp p) A 1).toAddMonoidHom.toIntLinearMap

variable (p : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A]

theorem tensor_apply (x : A) : tensor p A x = 1 ⊗ₜ[ℤ] x := rfl

theorem tensor_local [Free ℤ A] :
    IsLocalizedModule (primeIdeal p).primeCompl (tensor p A) := by
  let b := Free.chooseBasis ℤ A
  apply local_of_basis _ b (b.baseChange (Zp p))
  intro a
  exact Basis.baseChange_apply (Zp p) b a

attribute [local instance] tensor_local

variable {A} [Free ℤ A] {G : Type} [Group G] (ρ : Representation ℤ G A)

def tensorRep : Representation (Zp p) G (tensorModel p A) :=
  localRep (p := p) (tensor p A) ρ

@[simp] theorem tensorRep_apply (g : G) (x : A) :
    tensorRep p ρ g (tensor p A x) = tensor p A (ρ g x) :=
  localRep_apply (p := p) (tensor p A) ρ g x

end
end CommutingLifts.LieVertices.MapLift
