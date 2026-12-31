module
public import CommutingLifts.LieVerticesPlaceAssemble

/-!
# Indexing the primary factors first by admissible orbit and then by ramified prime.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module TensorProduct Higher Dynkin Smith CycleCount
namespace OrbitTorsion

variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K] {ξ : K}
    {M X : Type} [AddCommGroup M] [Module R M] {n m : ℕ}
    [MulAction (Sn n) X] {ρ : Rep R (Sn n) M} (b : Monomial ρ X)

abbrev Rows (ξ : K) (W : ℕ → Type) :=
  ∀ o : Good b ξ, ∀ p : ↥(mult o.val).primeFactors, W p.val

abbrev Columns (ξ : K) (W : ℕ → Type) (m : ℕ) :=
  ∀ p : ↥m.primeFactors, Lost b ξ p.val → W p.val

variable [CharZero K] (hn : 1 ≤ n) (hm : m ≠ 0) (hc : ∀ g x, (b.c g x)^m = 1)
    (hξ : IsPrimitiveRoot ξ n) (W : ℕ → Type)
    [∀ q, AddCommGroup (W q)] [∀ q, Module R (W q)]

def flip : Columns b ξ W m ≃ₗ[R] Rows b ξ W where
  toFun x o p :=
    let hp := Nat.mem_primeFactors.mp p.property
    let hd := admissible_divides b hn hξ hc o.property
    x ⟨p.val,Nat.mem_primeFactors.mpr ⟨hp.1,hp.2.1.trans hd,hm⟩⟩
      ⟨o.val,o.property,hp.2.1⟩
  invFun y p o := y ⟨o.val,o.property.1⟩ ⟨p.val,Nat.mem_primeFactors.mpr
    ⟨(Nat.mem_primeFactors.mp p.property).1,o.property.2,(mult_pos hn o.val).ne'⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype X]

def numbering (z : ℕ → R) (ξ : K) (m : ℕ) :
    Blocks m (loss b ξ) z ≃ₗ[R] Columns b ξ (fun p => CycloQuot.Residue (z p)) m :=
  LinearEquiv.piCongrRight fun p =>
    (LinearEquiv.piCongrLeft R (fun _ : Fin (loss b ξ p.val) => CycloQuot.Residue (z p.val))
      (Fintype.equivFin (Lost b ξ p.val))).symm

end OrbitTorsion

end LieVertices

end
end CommutingLifts
