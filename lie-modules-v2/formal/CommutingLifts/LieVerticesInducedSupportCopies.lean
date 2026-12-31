module

public import CommutingLifts.LieVerticesInducedSupportTwist

/-!
# Decomposition into copies of the conjugates without a stability hypothesis
-/

@[expose] public section

namespace CommutingLifts.LieVertices.InducedCorner
noncomputable section

open Module Actual
open scoped TensorProduct
open scoped Classical

namespace Data

variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    (A : Data K P H S D T)
    {N : Subgroup G} (h : H ≤ N)

variable [Fintype D]

include A in
theorem finite_summand : Module.Finite K T :=
  Module.Finite.of_injective A.i (Function.LeftInverse.injective (show
    Function.LeftInverse A.j A.i from A.split))

def summandCoords : T ≃ₗ[K] (Fin (finrank K T) → K) := by
  letI := A.finite_summand
  exact (Module.finBasis K T).equivFun

/-- Each tensor coordinate splits into dim(T) copies of the first factor. -/
def tensorCopies : S ⊗[K] T ≃ₗ[K] (Fin (finrank K T) → S) :=
  (TensorProduct.congr (LinearEquiv.refl K S) A.summandCoords).trans
    (TensorProduct.piScalarRight K K S _)

theorem tensorCopies_pure (s : S) (t : T) (j : Fin (finrank K T)) :
    A.tensorCopies (s ⊗ₜ[K] t) j = A.summandCoords t j • s := by
  rw [tensorCopies, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]

theorem tensorCopies_P (p : P) (u : S ⊗[K] T) (j : Fin (finrank K T)) :
    A.tensorCopies (A.tensorRep (Subgroup.inclusion A.le p) u) j =
      MonoidAlgebra.of K P p • A.tensorCopies u j := by
  induction u using TensorProduct.inductionOn with
  | tmul s t =>
    rw [A.tensor_on_P, A.tensorCopies_pure, A.tensorCopies_pure, smul_comm]
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv, smul_add]

variable [DecidableEq D]

/-- Coordinates on the supported image, indexed by the coset and the summand basis. -/
def twistedCopies : (A.localProj h).range ≃ₗ[K]
    (N ⧸ H.subgroupOf N → Fin (finrank K T) → S) :=
  ((A.localRangeEquiv h).trans (A.localCosets h)).trans
    (LinearEquiv.piCongrRight fun _ => A.tensorCopies)

theorem twistedCopies_apply (f : (A.localProj h).range) (q : N ⧸ H.subgroupOf N) :
    A.twistedCopies h f q = A.tensorCopies (A.localCosets h (A.localRangeEquiv h f) q) := rfl

/-- Each coset carries the corresponding conjugate action of P. -/
theorem twistedCopies_shift (hN : N ≤ NormGroup P) (p : P) (f : (A.localProj h).range)
    (q : N ⧸ H.subgroupOf N) (j : Fin (finrank K T)) :
    A.twistedCopies h (A.localShift h (Subgroup.inclusion (A.le.trans h) p) f) q j =
      MonoidAlgebra.of K P (conjugateP hN (rep q) p) • A.twistedCopies h f q j := by
  rw [A.twistedCopies_apply, A.localRangeEquiv_shift, A.localCosets_P h hN,
    A.tensorCopies_P, A.twistedCopies_apply]

end Data

end
end CommutingLifts.LieVertices.InducedCorner
