module

public import CommutingLifts.LieVerticesAffineRegularBase

/-!
# The common integral orbit at all coefficients
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module Relative.Primal
open scoped TensorProduct Relative.Affine Source.Elementary


namespace OrbitBasis

variable {G S X Y U V : Type} [Group G] [Fintype G] [CommRing S]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
    [Module S U] [Module S V]
    {ρ : Representation ℤ G (X ⊗[ℤ] Y)} (b : OrbitBasis ρ)
    (σ : Representation S G (U ⊗[S] V))
    (a : X ⊗[ℤ] Y →ₗ[ℤ] U ⊗[S] V) (ha : IsBaseChange S a)

include ha in
theorem extend_pair (he : ∀ g x, a (ρ g x) = σ g (a x)) :
    ∃ c : OrbitBasis σ, (∀ g, c.basis g = a (b.basis g)) ∧
      ∀ x g, c.coord (a x) g = (b.coord x g : S) :=
  ⟨b.extend σ ha he, b.extend_basis σ ha he, b.extend_coeff σ ha he⟩

end OrbitBasis

namespace Elementary

variable {G : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
    (h : Source.Elementary G p) (S : Type) [CommRing S]

theorem existsIntegral :
    ∃ c : OrbitBasis (tensor h S),
      (∀ g, c.basis g = castTensor h S ((regular h ℤ).basis g)) ∧
      ∀ x g, c.coord (castTensor h S x) g = ((regular h ℤ).coord x g : S) :=
  (regular h ℤ).extend_pair (tensor h S) (castTensor h S) (tensor_base h S) (tensor_cast_move h S)

/-- A single integral orbit, extended coefficientwise to every commutative ring. -/
def integralBasis : OrbitBasis (tensor h S) :=
  (existsIntegral h S).choose

theorem integral_same (g : MulAut G) :
    (integralBasis h S).basis g = castTensor h S ((regular h ℤ).basis g) :=
  (existsIntegral h S).choose_spec.1 g

theorem integral_coeff (x : h.lattice ℤ ⊗[ℤ] Dual ℤ (St h ℤ)) (g : MulAut G) :
    (integralBasis h S).coord (castTensor h S x) g = ((regular h ℤ).coord x g : S) :=
  (existsIntegral h S).choose_spec.2 x g

theorem integral_move (g : MulAut G) (x : h.lattice S ⊗[S] Dual S (St h S)) :
    (integralBasis h S).regular (tensor h S g x) =
      Representation.leftRegular S (MulAut G) g ((integralBasis h S).regular x) :=
  (integralBasis h S).intertwine g x

end Elementary

end
end CommutingLifts.LieVertices.AffineRegular
