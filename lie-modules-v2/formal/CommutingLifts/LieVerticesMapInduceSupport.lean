module

public import CommutingLifts.LieVerticesMapLiftCriterion
public import CommutingLifts.LieVerticesHigherRestriction

/-!
# The identity coset inside the function model of induction
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G B : Type} [CommRing R] [Group G] [AddCommGroup B] [Module R B]
    {P : Subgroup G} (σ : Representation R P B)

/-- Include the coefficient at the identity coset. -/
def seed : B →ₗ[R] induced σ where
  toFun := supported σ
  map_add' x y := by
    apply Subtype.ext
    funext t
    by_cases h : t ∈ P <;> simp [supported,h]
  map_smul' r x := by
    apply Subtype.ext
    funext t
    by_cases h : t ∈ P <;> simp [supported,h]

@[simp] theorem seed_apply (x : B) (g : G) :
    (seed σ x).val g = if h : g ∈ P then σ ⟨g,h⟩ x else 0 := rfl

@[simp] theorem seed_one (x : B) : (seed σ x).val 1 = x := by
  rw [seed_apply,dite_eq_left P.one_mem]
  change σ 1 x = _
  rw [map_one,one_apply_eq_self]

theorem seed_move : seed σ ∈ MapLift.hom σ (Norms.sub (act σ) P) := by
  intro h x
  apply Subtype.ext
  funext t
  change (seed σ (σ h x)).val t = (seed σ x).val (t*h.val)
  by_cases ht : t ∈ P
  · rw [seed_apply,seed_apply,dite_eq_left ht,dite_eq_left (P.mul_mem ht h.property)]
    exact (congrArg (fun F : Module.End R B => F x)
      (map_mul σ (⟨t,ht⟩ : P) h)).symm
  have hh : t*h.val ∉ P := by
    intro he
    exact ht (by simpa using P.mul_mem he (P.inv_mem h.property))
  rw [seed_apply,seed_apply,dite_eq_right ht,dite_eq_right hh]

end
end CommutingLifts.LieVertices.MapInduce
