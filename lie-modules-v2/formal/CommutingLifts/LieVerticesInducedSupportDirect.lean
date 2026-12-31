module

public import CommutingLifts.LieVerticesInducedSupportCopies

/-!
# Restriction of the supported image to P as a direct sum of copies of S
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

variable [Fintype D] [DecidableEq D]
    (hN : N ≤ NormGroup P) (hS : ConjugacyStable K S hN)

/-- A separate conjugacy isomorphism may be used for each coset. -/
def copies : (A.localProj h).range ≃ₗ[K] (N ⧸ H.subgroupOf N → Fin (finrank K T) → S) :=
  (A.twistedCopies h).trans (LinearEquiv.piCongrRight fun q =>
    LinearEquiv.piCongrRight fun _ => Classical.choose (hS (rep q)))

theorem copies_apply (f : (A.localProj h).range) (q : N ⧸ H.subgroupOf N)
    (j : Fin (finrank K T)) :
    A.copies h hN hS f q j =
      Classical.choose (hS (rep q)) (A.twistedCopies h f q j) := rfl

theorem copies_shift (p : P) (f : (A.localProj h).range) :
    A.copies h hN hS (A.localShift h (Subgroup.inclusion (A.le.trans h) p) f) =
      MonoidAlgebra.of K P p • A.copies h hN hS f := by
  funext q j
  change A.copies h hN hS _ q j = MonoidAlgebra.of K P p • A.copies h hN hS f q j
  rw [A.copies_apply, A.twistedCopies_shift h hN, A.copies_apply]
  exact Classical.choose_spec (hS (rep q)) p _

variable [Fintype (N ⧸ H.subgroupOf N)]

/-- The rank formula needs neither normalization of P by N nor conjugacy stability. -/
theorem localRange_finrank :
    finrank K (A.localProj h).range =
      (H.subgroupOf N).index * (finrank K S * finrank K T) := by
  let e := TensorProduct.piScalarRight K K (S ⊗[K] T) (N ⧸ H.subgroupOf N)
  rw [(A.localRangeEquiv h).finrank_eq, (A.localCosets h).finrank_eq, ← e.finrank_eq,
    Module.finrank_tensorProduct, Module.finrank_pi, Module.finrank_tensorProduct,
    Subgroup.index_eq_card, Nat.card_eq_fintype_card, mul_comm]

/-- For finite index this is an actual direct sum. -/
def directCopies : (A.localProj h).range ≃ₗ[K]
    DirectSum ((N ⧸ H.subgroupOf N) × Fin (finrank K T)) (fun _ => S) :=
  ((A.copies h hN hS).trans (LinearEquiv.curry K S _ _).symm).trans
    (DirectSum.linearEquivFunOnFintype K _ (fun _ => S)).symm

theorem directCopies_apply (f : (A.localProj h).range)
    (q : N ⧸ H.subgroupOf N) (j : Fin (finrank K T)) :
    A.directCopies h hN hS f (q, j) = A.copies h hN hS f q j := by
  let e := DirectSum.linearEquivFunOnFintype K
    ((N ⧸ H.subgroupOf N) × Fin (finrank K T)) (fun _ => S)
  change e (A.directCopies h hN hS f) (q, j) = _
  rw [directCopies, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- Equivariance for the original P-action on every summand. -/
theorem directCopies_shift (p : P) (f : (A.localProj h).range) :
    A.directCopies h hN hS (A.localShift h (Subgroup.inclusion (A.le.trans h) p) f) =
      MonoidAlgebra.of K P p • A.directCopies h hN hS f := by
  apply (DirectSum.linearEquivFunOnFintype K _ (fun _ => S)).injective
  funext y
  obtain ⟨q, j⟩ := y
  change A.directCopies h hN hS _ (q, j) =
    MonoidAlgebra.of K P p • A.directCopies h hN hS f (q, j)
  rw [A.directCopies_apply, A.copies_shift, A.directCopies_apply]
  rfl

end Data

end
end CommutingLifts.LieVertices.InducedCorner
