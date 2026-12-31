module
public import CommutingLifts.LieVerticesPlaceRank

/-!
# The cyclotomic integer ring and the elementary factors after restriction to ordinary integers.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module NumberField TensorProduct Higher Dynkin Smith CycleCount
namespace OrbitTorsion

variable {m n : ℕ} [NeZero m] {F : Type} [Field F] [NumberField F]
    [IsCyclotomicExtension {m} ℚ F] {K : Type} [Field K] [CharZero K] [Algebra (𝓞 F) K]
    (hK : Function.Injective (algebraMap (𝓞 F) K))
    {M X : Type} [AddCommGroup M] [Module (𝓞 F) M] [Fintype X]
    [MulAction (Sn n) X] {ρ : Rep (𝓞 F) (Sn n) M} (b : Monomial ρ X)
    (hn : 1 ≤ n) (hc : ∀ g x, (b.c g x)^m = 1) {ξ : K} (hξ : IsPrimitiveRoot ξ n)

include hn hc hξ hK in
theorem cyclotomic :
    finrank F ((ρ.asAlgebraHom (element (𝓞 F) n)).baseChange F).range = count b ξ ∧
    (∀ o : Good b ξ, mult o.val ∣ m) ∧
    (∀ z : ℕ → 𝓞 F, (∀ p, p ∈ m.primeFactors → IsPrimitiveRoot (z p) p) →
      Nonempty (Torsion ρ ≃ₗ[𝓞 F] Rows b ξ (fun p => CycloQuot.Residue (z p)))) ∧
    Nonempty (Torsion ρ ≃ₗ[ℤ] Rows b ξ (fun p => Fin (m.totient / (p-1)) → ZMod p)) := by
  refine ⟨fraction_rank hK b hn hξ F,fun o => admissible_divides b hn hξ hc o.property,
    orbit_formula hK b hn (NeZero.ne m) hc hξ,?_⟩
  have h := integer_formula hK b hn (NeZero.ne m) hc hξ
    (fun p => CycloQuot.integralZeta m F ^ (m / p))
    (fun _ hp => CycloQuot.divisor_root m F (Nat.mem_primeFactors.mp hp).2.1)
  rwa [CycloQuot.integer_rank m F] at h

end OrbitTorsion

end LieVertices

end
end CommutingLifts
