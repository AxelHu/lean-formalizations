module

public import CommutingLifts.LieVerticesHigherAllCohomology
public import Mathlib.RingTheory.IntegralDomain

/-!
# Cyclic image and projection of a nontrivial line character
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B : Type} [CommRing R] [IsDomain R] [CommGroup G]
    [CommGroup B] [Fintype B]

namespace Character

variable (χ : G × B →* Rˣ)

abbrev vertical := χ.comp (MonoidHom.inr G B)

abbrev intoImage := χ.rangeRestrict.comp (MonoidHom.inr G B)

omit [IsDomain R] in
theorem line_injective (hp : (Fintype.card B).Prime) (hn : vertical χ ≠ 1) :
    Function.Injective (intoImage χ) := by
  let : Fact (Nat.card B).Prime := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  apply (intoImage χ).ker_eq_bot_iff.mp
  refine (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_right ?_
  intro h
  apply hn
  refine MonoidHom.ext fun b => ?_
  have he : b ∈ (intoImage χ).ker := by rw [h]; exact Subgroup.mem_top _
  exact congrArg Subtype.val (show intoImage χ b = 1 from he)

variable [Finite G] (hp : (Fintype.card B).Prime)
    (hg : ∀ g : G, g ^ Fintype.card B = 1) (hn : vertical χ ≠ 1)

include hg in
theorem size_dvd : Nat.card χ.range ∣ Fintype.card B := by
  let : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  rw [← IsCyclic.iff_exponent_eq_card.mp (inferInstance : IsCyclic χ.range)]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  rintro ⟨_,⟨⟨x,y⟩,rfl⟩⟩
  apply Subtype.ext
  change (χ (x,y)) ^ Fintype.card B = 1
  rw [← map_pow,Prod.pow_mk,hg,pow_card_eq_one]
  exact map_one χ

def lineEquiv : B ≃* χ.range := by
  let : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  have hinj := line_injective χ hp hn
  refine MulEquiv.ofBijective (intoImage χ)
    ((Nat.bijective_iff_injective_and_card (intoImage χ)).mpr ⟨hinj,?_⟩)
  apply le_antisymm (Nat.card_le_card_of_injective _ hinj)
  rw [Nat.card_eq_fintype_card (α := B)]
  exact Nat.le_of_dvd hp.pos (size_dvd χ hg)

end Character

end
end CommutingLifts.LieVertices.Higher
