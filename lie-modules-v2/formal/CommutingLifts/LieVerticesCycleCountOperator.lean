module

public import CommutingLifts.LieVerticesCycleCountBase
public import CommutingLifts.LieVerticesCycleCountRank

/-!
# Dynkin operators commute with tensor extension and reduction
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycleCount
noncomputable section

open Module Finset Dynkin Higher MulAction
open scoped Classical

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (τ : Representation R (Sn n) M) (S : Type) [CommRing S] [Algebra R S]

/-- Scalar extension commutes with each partial product in the prescribed
order of the Dynkin factors. -/
theorem base_initial (i : ℕ) :
    (baseRep S τ).asAlgebraHom (Smith.initialProduct S n i) =
      (τ.asAlgebraHom (Smith.initialProduct R n i)).baseChange S := by
  induction i with
  | zero =>
    rw [Smith.initialProduct,Smith.initialProduct,map_one,map_one,LinearMap.baseChange_one]
  | succ i ih =>
    rw [Smith.initialProduct,Smith.initialProduct,map_mul,map_mul,ih,map_sub,map_sub,
      map_one,map_one,Representation.asAlgebraHom_of,Representation.asAlgebraHom_of,
      LinearMap.baseChange_mul,LinearMap.baseChange_sub,LinearMap.baseChange_one,base_apply]

theorem base_element :
    (baseRep S τ).asAlgebraHom (Smith.element S n) =
      (τ.asAlgebraHom (Smith.element R n)).baseChange S :=
  base_initial τ S (n-1)

variable {τ} {X : Type} [MulAction (Sn n) X] (b : Monomial τ X)

/-- On any reduced characteristic-p scalar extension the actual endomorphisms agree. -/
theorem residue_element {p m : ℕ} [Fact p.Prime] [CharP S p] [IsReduced S]
    (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1) :
    ((poweredRep b (stripExponent p m)).asAlgebraHom (Smith.element R n)).baseChange S =
      (τ.asAlgebraHom (Smith.element R n)).baseChange S := by
  rw [← base_element,← base_element,residue_rep b S hm hc]

variable [Fintype X] {K : Type} [Field K] [CharZero K] [Algebra R K] {ξ : K}

theorem tensor_rank (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    finrank K ((baseRep K τ).asAlgebraHom (Smith.element K n)).range = count b ξ :=
  rank_formula b (base b K) hn hξ (base_coeff b K)

/-- The formula for the image after extending the given R-linear operator. -/
theorem operator_rank (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    finrank K ((τ.asAlgebraHom (Smith.element R n)).baseChange K).range = count b ξ := by
  rw [← base_element,tensor_rank b hn hξ]

end
end CommutingLifts.LieVertices.CycleCount
