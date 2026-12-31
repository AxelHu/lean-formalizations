module

public import CommutingLifts.LieVerticesHigherRead

/-!
# The boundary case of the recurrence in both characteristics
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B I A : Type} [CommRing R] [Group G] [CommGroup B] [AddCommGroup A] [Module R A]

namespace Line

variable (χ : Option I → G →* B) (ρ : Rep R G A)

variable [Fintype I] [Fintype B]

def discard : Inv χ ρ →ₗ[R] (I → fixedSub ρ) where
  toFun x i := read χ ρ x (some i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem discard_injective (hp : IsSMulRegular A (Fintype.card B : R)) :
    Function.Injective (discard χ ρ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h (i : I) : values χ ρ x (some i) = 0 := congrArg Subtype.val (congrFun hx i)
  have he : values χ ρ x none + ∑ i, values χ ρ x (some i) = 0 :=
    hp ((values_sum χ ρ x).trans (smul_zero _).symm)
  simp only [h,sum_const_zero,add_zero] at he
  apply read_injective χ ρ
  rw [map_zero]
  funext i
  cases i with
  | none => exact Subtype.ext he
  | some i => exact Subtype.ext (h i)

theorem discard_onto : Function.Surjective (discard χ ρ) := by
  intro y
  let v : Option I → fixedSub ρ := fun i => i.elim (-(∑ j, y j)) y
  have hz : (Fintype.card B : R) • ((v none).val + ∑ i, (v (some i)).val) = 0 := by
    change (Fintype.card B : R) • ((-(∑ j, y j) : fixedSub ρ).val + ∑ i, (y i).val) = 0
    rw [Submodule.coe_neg,Submodule.coe_sum,neg_add_cancel,smul_zero]
  obtain ⟨x,hx⟩ := realize χ ρ v hz
  exact ⟨x,funext fun i => congrFun hx (some i)⟩

def degreeZero (hp : IsSMulRegular A (Fintype.card B : R)) :
    GroupH (recursion χ ρ) 0 ≃ₗ[R] (I → GroupH ρ 0) :=
  (fixedIso _).trans ((LinearEquiv.ofBijective (discard χ ρ)
    ⟨discard_injective χ ρ hp,discard_onto χ ρ⟩).trans
      (LinearEquiv.piCongrRight fun _ => (fixedIso ρ).symm))

def degreeZeroMod (hp : (Fintype.card B : R) = 0) :
    GroupH (recursion χ ρ) 0 ≃ₗ[R] (Option I → GroupH ρ 0) :=
  (fixedIso _).trans ((LinearEquiv.ofBijective (read χ ρ)
    ⟨read_injective χ ρ,fun v => realize χ ρ v (by rw [hp,zero_smul])⟩).trans
      (LinearEquiv.piCongrRight fun _ => (fixedIso ρ).symm))

end Line

end
end CommutingLifts.LieVertices.Higher
