module

public import CommutingLifts.LieVerticesMapInduceFrobenius

/-!
# Integral Frobenius reciprocity without an index denominator
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G A B : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {P : Subgroup G}
    (ρ : Representation R G A) (σ : Representation R P B)

theorem at_seed (v : induced σ →ₗ[R] A) (hv : v ∈ MapLift.hom (act σ) ρ) :
    v.comp (seed σ) ∈ MapLift.hom σ (Norms.sub ρ P) := by
  intro h x
  rw [LinearMap.comp_apply,seed_move σ h x]
  exact hv h.val _

variable [Fintype G]

theorem frob_recover (v : induced σ →ₗ[R] A) (hv : v ∈ MapLift.hom (act σ) ρ) :
    frob ρ σ (v.comp (seed σ)) = v := by
  apply LinearMap.ext
  intro x
  have he := congrArg v (rebuild_read σ x)
  rw [rebuild,map_sum] at he
  rw [frob_apply]
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro q _
  exact (hv (rep q) _).symm

theorem frob_seed (u : B →ₗ[R] A) (hu : u ∈ MapLift.hom σ (Norms.sub ρ P)) :
    (frob ρ σ u).comp (seed σ) = u := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,frob,LinearMap.sum_apply,
    sum_eq_single_of_mem ((1 : G) : G ⧸ P) (mem_univ _)]
  · rw [term_mk ρ σ u hu,inv_one,seed_one,map_one,one_apply_eq_self]
  intro q _ h
  obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective q
  have ht : (t⁻¹ : G) ∉ P := by
    intro he
    exact h (QuotientGroup.eq.mpr (by simpa using he))
  rw [term_mk ρ σ u hu,seed_apply,dite_eq_right ht,map_zero,map_zero]

def reciprocity : MapLift.hom (act σ) ρ ≃ₗ[R] MapLift.hom σ (Norms.sub ρ P) where
  toFun v := ⟨v.val.comp (seed σ),at_seed ρ σ v.val v.property⟩
  invFun u := ⟨frob ρ σ u.val,frob_move ρ σ u.val u.property⟩
  left_inv v := Subtype.ext (frob_recover ρ σ v.val v.property)
  right_inv u := Subtype.ext (frob_seed ρ σ u.val u.property)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end CommutingLifts.LieVertices.MapInduce
