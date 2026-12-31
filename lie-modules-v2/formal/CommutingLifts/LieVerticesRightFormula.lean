module
public import CommutingLifts.LieVerticesRightLines

/-!
# The right-hand Dynkin operator, over the same general order.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Dynkin Smith MulOpposite CycleCount OrbitTorsion
namespace RightAction

variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
    {K : Type} [Field K] [CharZero K] [Algebra R K] (hK : Function.Injective (algebraMap R K))
    {V X : Type} [AddCommGroup V] [Module R V] {n m : ℕ} [Fintype X] [MulAction (Sn n) X]
    {τ : Representation R (Sn n)ᵐᵒᵖ V} (u : Lines τ X)
    (hn : 1 ≤ n) (hm : m ≠ 0) (hc : ∀ g x, (u.c g x)^m = 1)
    {ξ : K} (hξ : IsPrimitiveRoot ξ n)

omit [CharZero R] [IsDedekindDomain R] in
include hn hξ hK in
theorem rank (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] :
    finrank F ((acting τ (element R n)).baseChange F).range = count (lines u) ξ := by
  rw [transpose_rank _ _ _ _ (transpose τ u.a (element R n))]
  exact fraction_rank hK (lines u) hn hξ F

variable [Module.Finite ℤ R] [Module.Free ℤ R] (z : ℕ → R)
    (hz : ∀ p, p ∈ m.primeFactors → IsPrimitiveRoot (z p) p)

include hn hm hc hξ hK hz in
theorem torsion :
    Nonempty (Submodule.torsion R (V ⧸ (acting τ (element R n)).range)
      ≃ₗ[R] Rows (lines u) ξ (fun p => CycloQuot.Residue (z p))) := by
  obtain ⟨e⟩ := transpose_torsion _ _ _ _ (transpose τ u.a (element R n))
  obtain ⟨f⟩ := orbit_formula hK (lines u) hn hm (fun g x => hc g (g • x)) hξ z hz
  exact ⟨e.trans f⟩

end RightAction

end LieVertices

end
end CommutingLifts
