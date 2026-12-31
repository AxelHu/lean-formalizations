module
public import CommutingLifts.LieVerticesSpreadTransfer

/-!
# Every restriction of the quotient to a p-group after changing coefficients.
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
variable {J : Type} [Group J] [Fintype J] (i : J →* T) (hi : Function.Injective i)
    (R : Type) [CommRing R] [Nontrivial R] [Algebra (Zp p) R]

attribute [local instance] MapLift.tower

include hi in
set_option maxHeartbeats 480000 in
theorem image_section (hn : 1 ≤ n) (hj : IsPGroup p J) :
    SupportedCopies (R := R) (A := ↥(imageSpace R φ)) (J := J) p
      ((imageRep R φ hφ).comp i) := by
  let := LieLattice.local_lie p n
  exact norm_transport p φ hφ i (G := ↥H) (T := T) (J := J)
    (A := ↥(integralLie n)) (L := ↥(ideal (element (Zp p) n)))
    (S := R) (B := ↥(ideal (element R n))) (ρ := model ℤ H)
    (ρl := model (Zp p) H) (ρS := model R H) (localLie p n) (toLie R n)
    (model_local (p := p) H) (model_move R H) (kernel_cover φ hn) (lie_base R hn)
    (section_sub φ hφ i hi hn hj)

include hi in
theorem fixed_section (hn : 1 ≤ n) (hj : IsPGroup p J) (hr : IsRegular (Fintype.card φ.ker : R)) :
    SupportedCopies (R := R) (A := ↥(fixedSpace R φ)) (J := J) p
      ((quotientLie R φ hφ).comp i) := by
  let := LieLattice.local_lie p n
  exact fixed_transport p φ hφ i (G := ↥H) (T := T) (J := J)
    (A := ↥(integralLie n)) (L := ↥(ideal (element (Zp p) n)))
    (S := R) (B := ↥(ideal (element R n))) (ρ := model ℤ H)
    (ρl := model (Zp p) H) (ρS := model R H) (localLie p n) (toLie R n)
    (model_local (p := p) H) (model_move R H) (kernel_cover φ hn) (lie_base R hn)
    (section_sub φ hφ i hi hn hj) hr

end Spread

end LieVertices

end
end CommutingLifts
