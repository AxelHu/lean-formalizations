module
public import CommutingLifts.LieVerticesTateRank
public import CommutingLifts.LieVerticesTorsionBaseAtPrime
public import CommutingLifts.LieVerticesFiniteGlueTensor
public import CommutingLifts.LieVerticesCycloQuotIntegers

/-!
# Embedding the localization at a finite place and preserving the orbit test.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module TensorProduct Higher Dynkin Smith CycleCount
namespace OrbitTorsion

variable {R : Type} [CommRing R] [IsDomain R]
    {K : Type} [Field K] [Algebra R K] (hK : Function.Injective (algebraMap R K))
    (S : Type) [CommRing S] [Algebra R S] (Q : Ideal R) [Q.IsPrime] [IsLocalization.AtPrime S Q]

include hK Q in
theorem embedding : ∃ j : S →+* K, Function.Injective j ∧
    ∀ x, j (algebraMap R S x) = algebraMap R K x := by
  have hu (y : Q.primeCompl) : IsUnit (algebraMap R K y.val) := by
    apply isUnit_iff_ne_zero.mpr
    rw [map_ne_zero_iff _ hK]
    exact fun h => (Ideal.mem_primeCompl_iff.mp y.property) (h ▸ Q.zero_mem)
  refine ⟨IsLocalization.lift hu, (IsLocalization.lift_injective_iff hu).mpr ?_,
    IsLocalization.lift_eq hu⟩
  intro x y
  rw [(IsLocalization.injective S Q.primeCompl_le_nonZeroDivisors).eq_iff, hK.eq_iff]

omit [IsDomain R] in
theorem residual [Module.Finite ℤ R] (I : Ideal R) [I.IsMaximal] :
    ∃ p : ℕ, p.Prime ∧ (p : R) ∈ I := by
  let J := I.under ℤ
  have hJ : J.IsMaximal := Ideal.IsMaximal.under ℤ I
  have hj : J ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int _
  have ht := (Ideal.isPrime_iff_of_isPrincipalIdealRing_of_noZeroDivisors.mp hJ.isPrime).resolve_left hj
  obtain ⟨q,hq,e⟩ := ht
  have hmem : (q.natAbs : ℤ) ∈ J := by
    rw [e,← q.span_natAbs]
    exact Ideal.subset_span (Set.mem_singleton _)
  refine ⟨q.natAbs,Int.prime_iff_natAbs_prime.mp hq,?_⟩
  change algebraMap ℤ R (q.natAbs : ℤ) ∈ I at hmem
  rwa [map_natCast] at hmem

variable {M X : Type} [AddCommGroup M] [Module R M] {n : ℕ} [Fintype X]
    [MulAction (Sn n) X] {ρ : Rep R (Sn n) M} (b : Monomial ρ X) [Algebra S K]

omit [IsDomain R] in
theorem same_loss (ξ : K) (p : ℕ)
    (hj : ∀ x, algebraMap S K (algebraMap R S x) = algebraMap R K x) :
    loss (base b S) ξ p = loss b ξ p := by
  unfold loss Lost
  have h : Admissible (base b S) ξ = Admissible b ξ := by
    funext o
    unfold Admissible weight
    rw [← base_coeff,hj]
  rw [h]

end OrbitTorsion

end LieVertices

end
end CommutingLifts
