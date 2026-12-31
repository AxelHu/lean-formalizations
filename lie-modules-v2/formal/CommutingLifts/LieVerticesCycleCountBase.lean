module

public import CommutingLifts.LieVerticesCycleCountPower
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Actual scalar extension and identical residue actions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycleCount
noncomputable section

open Module Finset Higher MulAction TensorProduct
open scoped Classical

variable {G R M X : Type} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
    [MulAction G X] {τ : Representation R G M} (b : Monomial τ X)

variable (S : Type) [CommRing S] [Algebra R S]

/-- Change coefficients by the linear maps on the actual tensor product. -/
def baseRep (τ : Representation R G M) : Representation S G (S ⊗[R] M) where
  toFun g := (τ g).baseChange S
  map_one' := by rw [map_one,LinearMap.baseChange_one]
  map_mul' g h := by rw [map_mul,LinearMap.baseChange_mul]

theorem base_apply (g : G) : baseRep S τ g = (τ g).baseChange S := rfl

def base : Monomial (baseRep S τ) X where
  basis := b.basis.baseChange S
  c g x := Units.map (algebraMap R S).toMonoidHom (b.c g x)
  move g x := by
    rw [base_apply,Basis.baseChange_apply,Basis.baseChange_apply,LinearMap.baseChange_tmul,
      b.move,Units.coe_map,TensorProduct.tmul_smul]
    exact (IsScalarTower.algebraMap_smul S (b.c g x : R) _).symm

theorem base_coeff (g : G) (x : X) :
    algebraMap R S (b.c g x : R) = ((base b S).c g x : S) := rfl

theorem base_move (g : G) (x : X) :
    baseRep S τ g (b.basis.baseChange S x) =
      algebraMap R S (b.c g x : R) • b.basis.baseChange S (g • x) := (base b S).move g x

variable {p m : ℕ} [Fact p.Prime] [CharP S p] [IsReduced S]

/-- The two reductions are equal as representations on S ⊗ M. -/
theorem residue_rep (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1) :
    baseRep S (poweredRep b (stripExponent p m)) = baseRep S τ := by
  apply MonoidHom.ext
  intro g
  apply (b.basis.baseChange S).ext
  intro x
  rw [base_move b]
  change baseRep S (poweredRep b (stripExponent p m)) g
      ((stripped b p m).basis.baseChange S x) = _
  rw [base_move (stripped b p m),residue_coeff b (algebraMap R S) hm hc,stripped_basis]

end
end CommutingLifts.LieVertices.CycleCount
