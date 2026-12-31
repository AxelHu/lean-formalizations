module
public import CommutingLifts.LieVerticesSpreadCover

/-!
# Prime-independent integral comparison for ordinary kernel invariants in characteristic zero.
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

variable (R : Type) [CommRing R]

def fixedIntegral : fixedSpace ℤ φ →ₗ[ℤ] fixedSpace R φ :=
  fixedMap φ (toLie R n) (model_move R H)

theorem fixedIntegral_move (t : T) (x : fixedSpace ℤ φ) :
    fixedIntegral φ R (quotientLie ℤ φ hφ t x) =
      quotientLie R φ hφ t (fixedIntegral φ R x) :=
  fixedMap_move φ (toLie R n) (model_move R H) hφ t x

theorem fixedIntegral_base [IsDomain R] [CharZero R] (hn : 1 ≤ n) :
    IsBaseChange R (fixedIntegral φ R) :=
  fixedMap_base φ (toLie R n) (model_move R H) (kernel_cover φ hn) (lie_base R hn)
    (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

end Spread

end LieVertices

end
end CommutingLifts
