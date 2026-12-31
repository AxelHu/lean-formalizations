module
public import CommutingLifts.LieVerticesPlaceFlip

/-!
# Orbit-by-orbit torsion of the monomial Dynkin operator without principality.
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
theorem orbit_formula :
    Nonempty (Torsion ρ ≃ₗ[R] Rows b ξ (fun p => CycloQuot.Residue (z p))) := by
  obtain ⟨e⟩ := blocks hK b hn hm hc hξ z hz
  exact ⟨(e.trans (numbering b z ξ m)).trans (flip b hn hm hc hξ _)⟩

include hn hm hc hξ hK hz in
theorem integer_formula :
    Nonempty (Torsion ρ ≃ₗ[ℤ]
      Rows b ξ (fun p => Fin (finrank ℤ R / (p-1)) → ZMod p)) := by
  obtain ⟨e⟩ := orbit_formula hK b hn hm hc hξ z hz
  have component (o : Good b ξ) (q : ↥(mult o.val).primeFactors) :
      CycloQuot.Residue (z q.val) ≃ₗ[ℤ] (Fin (finrank ℤ R / (q.val-1)) → ZMod q.val) := by
    have h := Nat.mem_primeFactors.mp q.property
    let _ : Fact q.val.Prime := ⟨h.1⟩
    exact CycloQuot.residueEquiv (hz _ (Nat.mem_primeFactors.mpr
      ⟨h.1,h.2.1.trans (admissible_divides b hn hξ hc o.property),hm⟩))
  exact ⟨(e.restrictScalars ℤ).trans
    (LinearEquiv.piCongrRight fun o => LinearEquiv.piCongrRight (component o))⟩

end OrbitTorsion

end LieVertices

end
end CommutingLifts
