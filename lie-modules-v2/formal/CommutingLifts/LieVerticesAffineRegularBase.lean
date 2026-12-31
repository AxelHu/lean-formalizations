module

public import CommutingLifts.LieVerticesAffineRegularElementary
public import CommutingLifts.LieVerticesAffineRegularCoefficient

/-!
# Extension of the integral orbit on the original elementary lattices
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module Relative.Primal
open scoped TensorProduct Relative.Affine Source.Elementary

namespace Elementary

variable {G : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
    (h : Source.Elementary G p) (S : Type) [CommRing S]

def castLinear : St h ℤ →ₗ[ℤ] St h S :=
  letI := h.abelian
  letI := h.vector
  Change.building S (⊤ : Space (ZMod p) (Additive G))

theorem linear_base : IsBaseChange S (castLinear h S) := by
  let := h.abelian
  let := h.vector
  exact Change.building_base S _

theorem linear_cast_move (g : MulAut G) (x : St h ℤ) :
    castLinear h S (linear h ℤ g x) = linear h S g (castLinear h S x) := by
  let := h.abelian
  let := h.vector
  apply Subtype.ext
  funext a
  rw [linear_apply]
  exact congrArg (fun k : ℤ => (k : S)) (linear_apply h ℤ g x a)

theorem affine_base : IsBaseChange S (h.reduceMap S) := by
  let := h.abelian
  let := h.vector
  exact Change.affine_base S p (Additive G)

def castDual := Change.dual (linear_base h S)

theorem castDual_apply (l : Dual ℤ (St h ℤ)) (x : St h ℤ) :
    castDual h S l (castLinear h S x) = (l x : S) :=
  Change.dual_at (linear_base h S) l x

/-- Extension on the original affine chains and the dual of the building. -/
def castTensor : h.lattice ℤ ⊗[ℤ] Dual ℤ (St h ℤ) →ₗ[ℤ] h.lattice S ⊗[S] Dual S (St h S) :=
  Change.tensor (S := S) (h.reduceMap S) (castDual h S)

theorem castTensor_pure (x : h.lattice ℤ) (l : Dual ℤ (St h ℤ)) :
    castTensor h S (x ⊗ₜ[ℤ] l) = h.reduceMap S x ⊗ₜ[S] castDual h S l :=
  Change.tensor_pure (S := S) (a := h.reduceMap S) (b := castDual h S) x l

theorem tensor_base : IsBaseChange S (castTensor h S) := by
  let := h.abelian
  let := h.vector
  have hx := ordinary_free ℤ (⊤ : Space (ZMod p) (Additive G))
  let : Free ℤ (St h ℤ) := hx.1
  let : Module.Finite ℤ (St h ℤ) := hx.2
  exact Change.tensor_base (affine_base h S) (Change.dual_base (linear_base h S))

theorem tensor_cast_move (g : MulAut G) (z : h.lattice ℤ ⊗[ℤ] Dual ℤ (St h ℤ)) :
    castTensor h S (tensor h ℤ g z) = tensor h S g (castTensor h S z) :=
  Change.tensor_move (reduce_move h S)
    (Change.dual_move (linear_base h S) (linear_cast_move h S)) g z

end Elementary

end
end CommutingLifts.LieVertices.AffineRegular
