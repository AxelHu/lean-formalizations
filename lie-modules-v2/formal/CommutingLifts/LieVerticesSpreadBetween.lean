module
public import CommutingLifts.LieVerticesSpreadDeflate

/-!
# The actual Lie invariant lattices commute with localizations in characteristic zero.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Norms NormChange IndFixed Deflation
namespace Spread

variable {n p : ℕ} [Fact p.Prime] {T : Type} [Group T] {H : Subgroup (Sn n)}
    (φ : H →* T) (hφ : Function.Surjective φ)
variable (R S : Type) [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S]
    [CharZero S] [Algebra R S] (hn : 1 ≤ n)

theorem between (hn : 1 ≤ n) :
    ∃ f : fixedSpace R φ →ₗ[R] fixedSpace S φ, IsBaseChange S f ∧
      (∀ g x, f (quotientLie R φ hφ g x) = quotientLie S φ hφ g (f x)) ∧
      (∀ x, f (fixedIntegral φ R x) = fixedIntegral φ S x) :=
  compare_deflation (G := ↥H) (T := T) (R := R) (S := S) (U := ↥(integralLie n))
    (V := ↥(ideal (element R n))) (W := ↥(ideal (element S n)))
    (ρ := model ℤ H) (σ := model R H) (τ := model S H) φ hφ
    (toLie R n) (lie_base R hn) (toLie S n) (lie_base S hn)
    (model_move R H) (model_move S H) (kernel_cover φ hn)
    (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

theorem between_localized (D : Submonoid R) [IsLocalization D S] (hn : 1 ≤ n) :
    ∃ f : fixedSpace R φ →ₗ[R] fixedSpace S φ, IsLocalizedModule D f ∧
      (∀ g x, f (quotientLie R φ hφ g x) = quotientLie S φ hφ g (f x)) ∧
      (∀ x, f (fixedIntegral φ R x) = fixedIntegral φ S x) := by
  obtain ⟨f,hb,hm,he⟩ := between φ hφ R S hn
  exact ⟨f,(isLocalizedModule_iff_isBaseChange D S f).mpr hb,hm,he⟩

end Spread

end LieVertices

end
end CommutingLifts
