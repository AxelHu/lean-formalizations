module
public import CommutingLifts.LieVerticesSpreadLie
public import CommutingLifts.LieVerticesStableHomSaturation
public import CommutingLifts.LieVerticesNormChangeInverse
public import CommutingLifts.LieVerticesSmithInverse

/-!
# A generalized inverse for the Dynkin operator over arbitrary commutative coefficient rings.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module MonoidAlgebra Smith Norms
namespace StableHom

variable {R G M V : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (ρ : Representation R G M)

open Dynkin

variable {n : ℕ}

theorem integral_inverse (hn : 1 ≤ n) :
    ∃ B : End ℤ (A ℤ (Sn n)), right (element ℤ n) * B * right (element ℤ n) =
      right (element ℤ n) := by
  obtain ⟨B,hB⟩ := scaled_inverse (F := right (element ℤ n)) (k := 1)
    (MonoidAlgebra.basis (Sn n) ℤ) (lattice_saturated hn)
  rw [one_smul] at hB
  exact ⟨B,hB⟩

theorem right_inverse (R : Type) [CommRing R] (hn : 1 ≤ n) :
    ∃ B : End R (A R (Sn n)), right (element R n) * B * right (element R n) =
      right (element R n) := by
  obtain ⟨B,hB⟩ := integral_inverse hn
  exact ⟨_,NormChange.inverse_base (F := right (element ℤ n)) (H := right (element R n))
    (Spread.group_base R (Sn n)) (fun x => (Spread.coeff_right R n x).symm) B hB⟩

theorem saturated (R : Type) [CommRing R] [IsDomain R] (hn : 1 ≤ n) :
    Saturates (element R n) := by
  obtain ⟨B,hB⟩ := right_inverse R hn
  intro r hr x hx
  exact NormChange.mem_of_smul_mem hB
    (NormChange.regular_base (Spread.group_base R (Sn n)) (IsRegular.of_ne_zero hr)) hx

end StableHom

end LieVertices

end
end CommutingLifts
