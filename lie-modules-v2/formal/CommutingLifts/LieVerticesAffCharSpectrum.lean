module
public import CommutingLifts.LieVerticesAffineModule
public import CommutingLifts.LieVerticesNorms
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# A generator of every nontrivial elementary character quotient
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffChar
noncomputable section

open Finset
open scoped Classical

variable {G R : Type} [Group G] [CommRing R] {p : ℕ} [Fact p.Prime]
    (h : Source.Elementary G p) (χ : G →* Rˣ) (g : G)

omit [Fact p.Prime] in
include h in
/-- The character kernel is itself an elementary translation group. -/
theorem kernelElementary : Source.Elementary χ.ker p :=
  ⟨fun x y => Subtype.ext (h.comm _ _),fun x => Subtype.ext (by
    rw [Subgroup.coe_pow,Subgroup.coe_one,h.exponent])⟩

omit [Fact p.Prime] in
include h in
theorem power_one (x : G) : (χ x : R)^p = 1 := by
  rw [← Units.val_pow_eq_pow_val,← map_pow,h.exponent,map_one,Units.val_one]

include h in
theorem primitive (hg : χ g ≠ 1) : IsPrimitiveRoot (χ g : R) p :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (power_one h χ g)
    (fun e => hg (Units.ext e)))

variable [IsDomain R]

include h in
theorem generator (hg : χ g ≠ 1) (c : G ⧸ χ.ker) :
    ∃ i < p, (g : G ⧸ χ.ker)^i = c := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨i,hi,he⟩ := (primitive h χ g hg).eq_pow_of_pow_eq_one (power_one h χ x)
  refine ⟨i,hi,QuotientGroup.kerLift_injective χ ?_⟩
  rw [map_pow,QuotientGroup.kerLift_mk,QuotientGroup.kerLift_mk]
  exact Units.ext (by rw [Units.val_pow_eq_pow_val,he])

include h in
theorem divides (hg : χ g ≠ 1) (c : G ⧸ χ.ker) :
    1 - (χ g : R) ∣ 1 - (QuotientGroup.kerLift χ c : R) := by
  obtain ⟨i,_,rfl⟩ := generator h χ g hg c
  rw [map_pow,QuotientGroup.kerLift_mk,Units.val_pow_eq_pow_val]
  exact one_sub_dvd_one_sub_pow _ _

end
end CommutingLifts.LieVertices.AffChar
