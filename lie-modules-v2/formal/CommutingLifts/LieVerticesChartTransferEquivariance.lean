module

public import CommutingLifts.LieVerticesChartTransferTensor

/-!
# Tensor action and coefficient exponent after scalar extension
-/

@[expose] public section

namespace CommutingLifts.LieVertices.ChartTransfer
noncomputable section

open Finset Module Higher
open scoped Classical

open TensorProduct

section
variable {R S G A M U : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [Module S U] [IsScalarTower R S U]
    {ρ : Rep R G A} (τ : Rep R G M) {σ : Rep S G U}
    (f : A →ₗ[R] U) (move : ∀ g x, f (ρ g x) = σ g (f x))

include move in
theorem tensor_move (g : G) (z : A ⊗[R] M) :
    tensor S M f (ρ.tprod τ g z) =
      σ.tprod (CycleCount.baseRep S τ) g (tensor S M f z) := by
  induction z with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    rw [Representation.tprod_apply,TensorProduct.map_tmul,tensor_tmul,tensor_tmul,
      Representation.tprod_apply,TensorProduct.map_tmul,CycleCount.base_apply,
      LinearMap.baseChange_tmul,move]
end

variable {R G M X : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [MulAction G X] {τ : Rep R G M} (b : Monomial τ X)
    (S : Type) [CommRing S] [Algebra R S] {m : ℕ}

/-- Extension of scalars takes the coefficient cocycle to its image in the unit group. -/
theorem base_power (hc : ∀ g x, (b.c g x)^m = 1) (g : G) (x : X) :
    ((CycleCount.base b S).c g x)^m = 1 := by
  change (Units.map (algebraMap R S).toMonoidHom (b.c g x))^m = 1
  rw [← map_pow,hc,map_one]

end
end CommutingLifts.LieVertices.ChartTransfer
