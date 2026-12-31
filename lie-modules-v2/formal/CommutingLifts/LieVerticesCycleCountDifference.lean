module

public import CommutingLifts.LieVerticesCycleCountLoss

/-!
# The exact difference of characteristic-zero Dynkin ranks
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycleCount
noncomputable section

open Module Finset Dynkin Higher MulAction
open scoped Classical

variable {n : ℕ} {X : Type} [MulAction (Sn n) X]
local notation "Cyc" => cycle n n
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {τ : Representation R (Sn n) M} (b : Monomial τ X)
variable {K : Type} [Field K] [Algebra R K] {ξ : K} {p m : ℕ}
variable [Fintype X] [CharZero K]

/-- Coordinates on the image of the scalar extension of the original operator. -/
def operatorEquiv (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    ((τ.asAlgebraHom (Smith.element R n)).baseChange K).range ≃ₗ[K] (Good b ξ → K) := by
  have he : Smith.element K n = omegaElement K n := Smith.agrees K _ _
  rw [← base_element,he]
  exact imageEquiv b (base b K) hn hξ (base_coeff b K)

def splitCoordinates (A B K : Type) [Field K] :
    (A ⊕ B → K) ≃ₗ[K] (A → K) × (B → K) where
  toEquiv := Equiv.sumArrowEquivProdArrow A B K
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- This linear equivalence is obtained by separating the original orbit labels.
It uses scalar extension to the characteristic-zero field K. -/
def operatorPartition (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    (hp : p.Prime) (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1) :
    ((τ.asAlgebraHom (Smith.element R n)).baseChange K).range ≃ₗ[K]
      (((poweredRep b (stripExponent p m)).asAlgebraHom
        (Smith.element R n)).baseChange K).range × (Lost b ξ p → K) :=
  let coord := operatorEquiv b hn hξ
  let split := LinearEquiv.funCongrLeft K K (partition b hn hξ hp hm hc).symm
  let keep := (operatorEquiv (stripped b p m) hn hξ).symm
  ((coord.trans split).trans (splitCoordinates _ _ K)).trans
    (keep.prodCongr (LinearEquiv.refl K _))

theorem rank_split (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    (hp : p.Prime) (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1) :
    finrank K ((τ.asAlgebraHom (Smith.element R n)).baseChange K).range =
      finrank K (((poweredRep b (stripExponent p m)).asAlgebraHom
        (Smith.element R n)).baseChange K).range + loss b ξ p := by
  rw [operator_rank b hn hξ,operator_rank (stripped b p m) hn hξ,count_split b hn hξ hp hm hc]

theorem rank_difference (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    (hp : p.Prime) (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1) :
    finrank K ((τ.asAlgebraHom (Smith.element R n)).baseChange K).range -
      finrank K (((poweredRep b (stripExponent p m)).asAlgebraHom
        (Smith.element R n)).baseChange K).range = loss b ξ p := by
  rw [rank_split b hn hξ hp hm hc,Nat.add_sub_cancel_left]

theorem tensor_split (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    (hp : p.Prime) (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1) :
    finrank K ((baseRep K τ).asAlgebraHom (Smith.element K n)).range =
      finrank K ((baseRep K (poweredRep b (stripExponent p m))).asAlgebraHom
        (Smith.element K n)).range + loss b ξ p := by
  rw [base_element,base_element,rank_split b hn hξ hp hm hc]

end
end CommutingLifts.LieVertices.CycleCount
