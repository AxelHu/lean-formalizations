module

public import CommutingLifts.LieVerticesFiniteGlueProduct
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Local-to-global equivalence for finite modules in the tensor model
-/

@[expose] public section

namespace CommutingLifts.LieVertices.FiniteGlue
noncomputable section

open scoped TensorProduct
open scoped Classical

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Agreement after base change at every maximal ideal detects equality without finiteness. -/
theorem eq_of_atPrime {D E : M ≃ₗ[R] N} (h : ∀ (Q : Ideal R) [Q.IsMaximal],
    LinearEquiv.baseChange R (Localization.AtPrime Q) M N D =
      LinearEquiv.baseChange R (Localization.AtPrime Q) M N E) : D = E := by
  apply LinearEquiv.ext
  intro x
  apply diagonal_injective (fun q : MaximalSpectrum R =>
    TensorProduct.mk R (Localization.AtPrime q.asIdeal) N 1)
  funext q
  have he := DFunLike.congr_fun (h q.asIdeal) (1 ⊗ₜ[R] x)
  rw [LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul] at he
  exact he

variable [Finite M] [Finite N]

/-- Every prescribed family of local isomorphisms arises by base change of a global one. -/
theorem exists_atPrime (e : ∀ (Q : Ideal R) [Q.IsMaximal],
    (Localization.AtPrime Q ⊗[R] M) ≃ₗ[Localization.AtPrime Q] (Localization.AtPrime Q ⊗[R] N)) :
    ∃ E : M ≃ₗ[R] N, ∀ (Q : Ideal R) [Q.IsMaximal],
      LinearEquiv.baseChange R (Localization.AtPrime Q) M N E = e Q := by
  let f := fun q : MaximalSpectrum R => TensorProduct.mk R (Localization.AtPrime q.asIdeal) M 1
  let g := fun q : MaximalSpectrum R => TensorProduct.mk R (Localization.AtPrime q.asIdeal) N 1
  let d := fun q : MaximalSpectrum R => (e q.asIdeal).restrictScalars R
  refine ⟨glueEquiv f g d, ?_⟩
  intro Q hQ
  apply LinearEquiv.ext
  intro w
  obtain ⟨x, rfl⟩ := local_surjective Q.primeCompl
    (TensorProduct.mk R (Localization.AtPrime Q) M 1) w
  rw [TensorProduct.mk_apply, LinearEquiv.baseChange_tmul]
  exact glueEquiv_apply f g d ⟨Q, hQ⟩ x

/-- Gluing the given isomorphisms requires no extra compatibility data. -/
theorem existsUnique_atPrime (e : ∀ (Q : Ideal R) [Q.IsMaximal],
    (Localization.AtPrime Q ⊗[R] M) ≃ₗ[Localization.AtPrime Q] (Localization.AtPrime Q ⊗[R] N)) :
    ∃! E : M ≃ₗ[R] N, ∀ (Q : Ideal R) [Q.IsMaximal],
      LinearEquiv.baseChange R (Localization.AtPrime Q) M N E = e Q := by
  obtain ⟨E, hE⟩ := exists_atPrime e
  exact ⟨E, hE, fun _ h => eq_of_atPrime (fun Q _ => (h Q).trans (hE Q).symm)⟩

/-- Finite here means finite as a set. No hypotheses on the base ring beyond
commutativity are required. -/
theorem of_atPrime (h : ∀ (Q : Ideal R) [Q.IsMaximal], Nonempty
    ((Localization.AtPrime Q ⊗[R] M) ≃ₗ[Localization.AtPrime Q]
      (Localization.AtPrime Q ⊗[R] N))) : Nonempty (M ≃ₗ[R] N) := by
  obtain ⟨E, _⟩ := exists_atPrime (M := M) (N := N) (R := R) (fun Q _ => Classical.choice (h Q))
  exact ⟨E⟩

/-- Isomorphism of finite modules is equivalent to isomorphism at all maximal ideals. -/
theorem iff_atPrime : Nonempty (M ≃ₗ[R] N) ↔ ∀ (Q : Ideal R) [Q.IsMaximal], Nonempty
    ((Localization.AtPrime Q ⊗[R] M) ≃ₗ[Localization.AtPrime Q]
      (Localization.AtPrime Q ⊗[R] N)) := by
  refine ⟨?_, of_atPrime⟩
  rintro ⟨E⟩ Q _
  exact ⟨LinearEquiv.baseChange R (Localization.AtPrime Q) M N E⟩

end
end CommutingLifts.LieVertices.FiniteGlue
