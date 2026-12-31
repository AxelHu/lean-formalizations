module

public import CommutingLifts.LieVerticesKlyImage
public import CommutingLifts.LieVerticesSmithElement

/-!
# The Dynkin image and the primitive eigenspace for every representation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {K : Type} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    {n : ℕ} {ξ : K} (ρ : Representation K (Sn n) M)

local notation "A" => ρ.asAlgebraHom

variable [CharZero K]

/-- The map is the normalized major-index operator and the inverse
is the normalized Dynkin operator. Finite dimensionality is not needed. -/
def cyclicEquiv (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    (A (omegaElement K n)).range ≃ₗ[K] End.eigenspace (ρ (cycle n n)) ξ where
  toFun x := ⟨A (transform n ξ) x.val,into_eigenspace ρ hn hξ _⟩
  invFun y := ⟨A (dynkin K n) y.val,dynkin_in_range ρ _⟩
  map_add' x y := Subtype.ext (map_add (A (transform n ξ)) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (A (transform n ξ)) a x.val)
  left_inv x := by
    apply Subtype.ext
    change A (dynkin K n) (A (transform n ξ) x.val) = x.val
    obtain ⟨z,hz⟩ := x.property
    rw [← mul_apply_eq_comp,← map_mul,dynkin_normalized hn hξ,← hz,
      ← mul_apply_eq_comp,← map_mul,dynkin_left K hn]
  right_inv y := by
    apply Subtype.ext
    change A (transform n ξ) (A (dynkin K n) y.val) = y.val
    rw [← mul_apply_eq_comp,← map_mul,transform_dynkin hn hξ,transform_fixes ρ hn hξ y.property]

theorem omega_rank (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    finrank K (A (omegaElement K n)).range =
      finrank K (End.eigenspace (ρ (cycle n n)) ξ) :=
  (cyclicEquiv ρ hn hξ).finrank_eq

theorem cardinal_rank (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    Module.rank K (A (omegaElement K n)).range =
      Module.rank K (End.eigenspace (ρ (cycle n n)) ξ) :=
  (cyclicEquiv ρ hn hξ).rank_eq

/-- The same rank statement for the element used by the integral
presentation after changing coefficients to the given field. -/
theorem smith_rank (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    finrank K (A (Smith.element K n)).range =
      finrank K (End.eigenspace (ρ (cycle n n)) ξ) := by
  have he : Smith.element K n = omegaElement K n := Smith.agrees K _ _
  rw [he,omega_rank ρ hn hξ]

end
end CommutingLifts.LieVertices.Kly
