module
public import CommutingLifts.LieVerticesAffCharRank
public import CommutingLifts.LieVerticesAffCharEquivariant

/-!
# Fourier components of the affine source (Lemma fourier-aff)
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffChar
noncomputable section

open Finset
open scoped Classical

open Norms
open scoped Pointwise

variable {G R : Type} [Group G] [CommRing R] [IsDomain R]
    {p : ℕ} [Fact p.Prime] (h : Source.Elementary G p)
    (χ : G →* Rˣ) (hχ : χ ≠ 1) (ζ : R) (hζ : IsPrimitiveRoot ζ p)

include h hχ hζ in
/-- Any prescribed primitive root occurs among the values of the character. -/
theorem primitive_value : ∃ g : G, χ g ≠ 1 ∧ (χ g : R) = ζ := by
  have hn : ¬∀ x, χ x = 1 := fun hx => hχ (MonoidHom.ext hx)
  obtain ⟨x,hx⟩ := not_forall.mp hn
  obtain ⟨i,_,hi⟩ := (primitive h χ x hx).eq_pow_of_pow_eq_one hζ.pow_eq_one
  have he : (χ (x^i) : R) = ζ := by rw [map_pow,Units.val_pow_eq_pow_val,hi]
  exact ⟨x^i,fun hb => hζ.ne_one (Fact.out : p.Prime).one_lt
    (by rw [← he,hb,Units.val_one]),he⟩

variable [Fintype G] [CharZero R]

include hχ hζ in
/-- The stated formula with a prescribed primitive root of unity. -/
theorem norm_range_root :
    LinearMap.range (twist (h.translation R) χ).norm =
      (1 - ζ) • fixed (twist (h.translation R) χ) := by
  obtain ⟨g,hg,he⟩ := primitive_value h χ hχ ζ hζ
  rw [norm_range h χ g hg,he]

end
end CommutingLifts.LieVertices.AffChar
