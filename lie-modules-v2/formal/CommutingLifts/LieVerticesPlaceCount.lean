module
public import CommutingLifts.LieVerticesPlaceEmbedding

/-!
# The actual torsion over a finite place, including primes away from the coefficient order.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module TensorProduct Higher Dynkin Smith CycleCount
namespace OrbitTorsion

variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
    {K : Type} [Field K] [CharZero K] [Algebra R K] (hK : Function.Injective (algebraMap R K))
    {M X : Type} [AddCommGroup M] [Module R M] {n m p : ℕ} [Fintype X]
    [MulAction (Sn n) X] {ρ : Rep R (Sn n) M} (b : Monomial ρ X)
    (hn : 1 ≤ n) (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1)
    {ξ : K} (hξ : IsPrimitiveRoot ξ n)

abbrev Torsion (τ : Rep R (Sn n) M) :=
  ↥(Submodule.torsion R (M ⧸ (τ.asAlgebraHom (element R n)).range))

variable [Fact p.Prime] (Q : Ideal R) [Q.IsPrime] (hq : (p : R) ∈ Q)

include hK hn hm hc hξ hq in
theorem at_place {ζ : R} (hζ : p ∣ m → IsPrimitiveRoot ζ p) :
    Nonempty ((Localization.AtPrime Q ⊗[R] Torsion ρ) ≃ₗ[Localization.AtPrime Q]
      (Fin (loss b ξ p) → CycloQuot.Residue (algebraMap R (Localization.AtPrime Q) ζ))) := by
  let S := Localization.AtPrime Q
  have hi := IsLocalization.injective S Q.primeCompl_le_nonZeroDivisors
  let _ : CharZero S := charZero_of_injective_algebraMap hi
  let _ : IsDiscreteValuationRing S := ChartTransfer.atPrime_dvr S Q hq
  obtain ⟨j,hj,hjk⟩ := embedding hK S Q
  let _ := j.toAlgebra
  have hp := ChartTransfer.prime_nonunit S Q hq
  have hs := ChartTransfer.base_power b S hc
  have hl := same_loss S b ξ p hjk
  have step : Nonempty
      (↥(Submodule.torsion S ((S ⊗[R] M) ⧸
        ((ρ.asAlgebraHom (element R n)).baseChange S).range))
        ≃ₗ[S] (Fin (loss b ξ p) → CycloQuot.Residue (algebraMap R S ζ))) := by
    rw [← base_element,← hl]
    by_cases hd : p ∣ m
    · exact TransferZero.local_count hp (base b S) hn hs hj hξ hm
        ((hζ hd).map_of_injective hi)
    · rw [TransferZero.no_torsion (base b S) hp hn hs hd,loss_zero (base b S) hn hξ hs hd]
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  obtain ⟨e⟩ := step
  exact ⟨(TorsionBase.atPrime Q (ρ.asAlgebraHom (element R n))).trans e⟩

end OrbitTorsion

end LieVertices

end
end CommutingLifts
