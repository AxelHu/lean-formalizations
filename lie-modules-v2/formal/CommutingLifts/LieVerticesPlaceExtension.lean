module
public import CommutingLifts.LieVerticesPlaceFactors

/-!
# Base change and finiteness of the predicted primary blocks.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module TensorProduct
namespace OrbitTorsion

variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]
    (m : ℕ) (r : ℕ → ℕ) (z : ℕ → R)

def residueChange (a : R) :
    S ⊗[R] CycloQuot.Residue a ≃ₗ[S] CycloQuot.Residue (algebraMap R S a) := by
  have e := TorsionBase.principal S (1 - a)
  rw [map_sub,map_one] at e
  exact e

def blockChange :
    S ⊗[R] Blocks m r z ≃ₗ[S] Blocks m r (fun q => algebraMap R S (z q)) := by
  let e := piRight R S S (fun q : ↥m.primeFactors =>
    Fin (r q.val) → CycloQuot.Residue (z q.val))
  refine e.trans (LinearEquiv.piCongrRight ?_)
  intro q
  exact (piRight R S S (fun _ : Fin (r q.val) => CycloQuot.Residue (z q.val))).trans
    (LinearEquiv.piCongrRight fun _ => residueChange S (z q.val))

variable [IsDomain R] [Module.Free ℤ R] [Module.Finite ℤ R]

theorem finite_blocks (hz : ∀ q, q ∈ m.primeFactors → IsPrimitiveRoot (z q) q) :
    Finite (Blocks m r z) := by
  have hf (q : ↥m.primeFactors) : Finite (CycloQuot.Residue (z q.val)) := by
    let _ : Fact q.val.Prime := ⟨(Nat.mem_primeFactors.mp q.property).1⟩
    exact Finite.of_equiv _ (CycloQuot.residueEquiv (hz _ q.property)).symm.toEquiv
  unfold Blocks
  infer_instance

end OrbitTorsion

end LieVertices

end
end CommutingLifts
