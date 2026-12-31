module
public import CommutingLifts.LieVerticesPlaceEmbedding

/-!
# Only the matching rational prime can contribute to a finite place.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module TensorProduct IsLocalRing
namespace OrbitTorsion

variable {S : Type} [CommRing S] [IsDomain S] [IsLocalRing S]
    {p : ℕ} [Fact p.Prime] (hp : ¬ IsUnit (p : S))

include hp in
theorem off_prime {q : ℕ} [Fact q.Prime] (h : p ≠ q) {ζ : S}
    (hζ : IsPrimitiveRoot ζ q) : Subsingleton (CycloQuot.Residue ζ) := by
  have hu : IsUnit (q : S) := by
    let _ := TransferZero.residue_char hp
    by_contra hq
    have hz := LocalDefect.nonunit_zero hq
    rw [map_natCast] at hz
    exact CharP.cast_ne_zero_of_ne_of_prime (ResidueField S) Fact.out h hz
  have hz (x : CycloQuot.Residue ζ) : x = 0 := by
    apply hu.smul_eq_zero.mp
    rw [Nat.cast_smul_eq_nsmul]
    exact CycloQuot.prime_kills hζ x
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

variable (m : ℕ) (r : ℕ → ℕ) (z : ℕ → S)

abbrev Blocks := ∀ q : ↥m.primeFactors, Fin (r q.val) → CycloQuot.Residue (z q.val)

omit [IsDomain S] [IsLocalRing S] in
def select {ι : Type} (i : ι) (N : ι → Type) [∀ j, AddCommGroup (N j)]
    [∀ j, Module S (N j)] (h : ∀ j, i ≠ j → Subsingleton (N j)) :
    (∀ j, N j) ≃ₗ[S] N i :=
  LinearEquiv.ofBijective (LinearMap.proj i)
    ⟨by
      intro x y he
      funext j
      by_cases hij : i = j
      · subst j
        exact he
      · exact (h j hij).elim _ _,
     fun x => ⟨Pi.single i x,Pi.single_eq_same i x⟩⟩

variable (hz : ∀ q, q ∈ m.primeFactors → IsPrimitiveRoot (z q) q)

include hp hz in
theorem matching (hm : m ≠ 0) (hr : ¬ p ∣ m → r p = 0) :
    Nonempty (Blocks m r z ≃ₗ[S] (Fin (r p) → CycloQuot.Residue (z p))) := by
  have hs (j : ↥m.primeFactors) (hj : p ≠ j.val) :
      Subsingleton (Fin (r j.val) → CycloQuot.Residue (z j.val)) := by
    let _ : Fact j.val.Prime := ⟨(Nat.mem_primeFactors.mp j.property).1⟩
    let _ := off_prime hp hj (hz _ j.property)
    infer_instance
  by_cases hd : p ∣ m
  · let i : ↥m.primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨Fact.out,hd,hm⟩⟩
    exact ⟨select i (fun j => Fin (r j.val) → CycloQuot.Residue (z j.val))
      (fun j h => hs j (fun e => h (Subtype.ext e)))⟩
  · have h : Subsingleton (Blocks m r z) := by
      constructor
      intro x y
      funext j
      exact (hs j (fun e => hd (e.symm ▸ (Nat.mem_primeFactors.mp j.property).2.1))).elim _ _
    rw [hr hd]
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end OrbitTorsion

end LieVertices

end
end CommutingLifts
