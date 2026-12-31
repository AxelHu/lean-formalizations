module
public import CommutingLifts.LieVerticesPlaceExtension
public import CommutingLifts.LieVerticesPlaceCount

/-!
# The finite-place comparison recovers torsion over the original Dedekind domain.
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
    [Module.Finite ℤ R] [Module.Free ℤ R] (z : ℕ → R)
    (hz : ∀ p, p ∈ m.primeFactors → IsPrimitiveRoot (z p) p)

include hn hm hc hξ hK hz in
theorem blocks :
    Nonempty (Torsion ρ ≃ₗ[R] Blocks m (loss b ξ) z) := by
  let _ := Module.Finite.of_basis b.basis
  have ht : Finite (Torsion ρ) := TorsionBase.finite_cokernel (ρ.asAlgebraHom (element R n))
  have hf := finite_blocks m (loss b ξ) z hz
  apply FiniteGlue.of_atPrime
  intro Q hQ
  obtain ⟨p,hp,hq⟩ := residual Q
  let _ : Fact p.Prime := ⟨hp⟩
  let S := Localization.AtPrime Q
  have hi := IsLocalization.injective S Q.primeCompl_le_nonZeroDivisors
  obtain ⟨e⟩ := at_place hK b hn hm hc hξ Q hq (ζ := z p)
    (fun hd => hz p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩))
  have hu := ChartTransfer.prime_nonunit S Q hq
  obtain ⟨f⟩ := matching hu m (loss b ξ) (fun q => algebraMap R S (z q))
    (fun q h => (hz q h).map_of_injective hi) hm (loss_zero b hn hξ hc)
  exact ⟨(e.trans f.symm).trans (blockChange S m (loss b ξ) z).symm⟩

end OrbitTorsion

end LieVertices

end
end CommutingLifts
