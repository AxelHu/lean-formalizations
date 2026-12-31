module

public import CommutingLifts.LieVerticesHigherSourceFirst

/-!
# First cohomology in terms of the ordinary restriction multiplicities
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G I A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {P : I → Subgroup G}

open Norms

variable {B : Type} [CommGroup B] [Fintype B]

namespace Powers

def family (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    {J : Type} [Fintype J] (c : J → ℕ) :
    ((j : J) → Fin (c j) → M) ≃ₗ[R] (Fin (∑ j, c j) → M) :=
  let e : ((j : J) → Fin (c j) → M) ≃ₗ[R] (((j : J) × Fin (c j)) → M) :=
    { toFun := fun x j => x j.1 j.2
      invFun := fun v j u => v ⟨j,u⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.trans (LinearEquiv.funCongrLeft R M (Fintype.equivOfCardEq
    (by simp [Fintype.card_sigma])))

end Powers

namespace InducedCopies

variable {ρ : Rep R G A} {σ : ∀ i, Rep R (P i) (N i)} {m : I → ℕ}
    (D : InducedCopies ρ σ m)

variable [Fintype I] [IsDomain R] [IsPrincipalIdealRing R]

def first_iso {a : I → ℕ} (h : ∀ i, Listed B (σ i) (a i))
    (s : B) (hs : Generates s) (hr : (Fintype.card B : R) ≠ 0) :
    GroupH ρ 1 ≃ₗ[R] (Fin (∑ i, m i * Series.count (Fintype.card B) (a i)) →
      Reduction (Fintype.card B : R) R) := by
  let c := fun j : (i : I) × Fin (m i) => Series.count (Fintype.card B) (a j.1)
  have he : ∑ j, c j = ∑ i, m i * Series.count (Fintype.card B) (a i) := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    change (∑ _ : Fin (m i), Series.count (Fintype.card B) (a i)) = _
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← he]
  let e (j : (i : I) × Fin (m i)) :
      GroupH (σ j.1) 1 ≃ₗ[R] (Fin (c j) → Reduction (Fintype.card B : R) R) :=
    (h j.1).first_iso s hs hr
  let f := LinearEquiv.piCongrRight e
  let g := Powers.family R (Reduction (Fintype.card B : R) R) c
  exact (iso D 1).trans (f.trans g)

end InducedCopies

end
end CommutingLifts.LieVertices.Higher
