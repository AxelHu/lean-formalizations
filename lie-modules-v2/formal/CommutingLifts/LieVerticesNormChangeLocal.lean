module

public import CommutingLifts.LieVerticesNormChangeRegular

/-!
# Localisation of the actual kernel invariants
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

variable (p : ℕ) [Fact p.Prime] {G T A L : Type} [Group G] [Group T]
    [AddCommGroup A] [AddCommGroup L] [Module (Zp p) L]
    {ρ : Representation ℤ G A} {ρl : Representation (Zp p) G L}
    (φ : G →* T) (a : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl a]
    (ha : ∀ g x, a (ρ g x) = ρl g (a x))
variable [Fintype G] [Free ℤ A] [Module.Finite ℤ A]
    (h : invariants ρ φ ≤ normSpace ρ φ)

omit [IsLocalizedModule (primeIdeal p).primeCompl a] in
theorem regular_local_order : IsRegular (Fintype.card φ.ker : Zp p) := by
  let _ := zp_charZero p
  exact IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

include ha h in
theorem local_covered : invariants ρl φ ≤ normSpace ρl φ :=
  covered_of_regular φ a ha h (localized_base p a) (regular_local_order p φ)

include h in
theorem local_fixed_base : IsBaseChange (Zp p) (fixedMap φ a ha) :=
  fixedMap_base φ a ha h (localized_base p a) (regular_local_order p φ)

include h in
theorem local_fixed_localized :
    IsLocalizedModule (primeIdeal p).primeCompl (fixedMap φ a ha) :=
  (isLocalizedModule_iff_isBaseChange (primeIdeal p).primeCompl (Zp p) _).mpr
    (local_fixed_base p φ a ha h)

end
end CommutingLifts.LieVertices.NormChange
