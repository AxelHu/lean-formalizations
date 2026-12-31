module
public import CommutingLifts.LieVerticesPlaceCount

/-!
# Transposed operators have the same torsion over an order with local principal ideals.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module TensorProduct
open scoped Matrix
namespace OrbitTorsion

variable {R U V ι : Type} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] [Fintype ι] [DecidableEq ι]
    (a : Basis ι R U) (b : Basis ι R V) (f : Module.End R U) (g : Module.End R V)
    (ht : LinearMap.toMatrix b b g = (LinearMap.toMatrix a a f)ᵀ)

include ht in
theorem transpose_change (S : Type) [CommRing S] [Algebra R S] :
    LinearMap.toMatrix (Algebra.TensorProduct.basis S b) (Algebra.TensorProduct.basis S b)
        (g.baseChange S) =
      (LinearMap.toMatrix (Algebra.TensorProduct.basis S a) (Algebra.TensorProduct.basis S a)
        (f.baseChange S))ᵀ := by
  rw [LinearMap.toMatrix_baseChange,LinearMap.toMatrix_baseChange,ht,Matrix.transpose_map]

variable [IsDedekindDomain R] [CharZero R] [Module.Finite ℤ R]

include ht in
theorem transpose_torsion :
    Nonempty (Submodule.torsion R (U ⧸ f.range) ≃ₗ[R] Submodule.torsion R (V ⧸ g.range)) := by
  let _ := Module.Finite.of_basis a
  let _ := Module.Finite.of_basis b
  let _ := TorsionBase.finite_cokernel f
  let _ := TorsionBase.finite_cokernel g
  apply FiniteGlue.of_atPrime
  intro Q hQ
  obtain ⟨p,hp,hq⟩ := residual Q
  let _ : Fact p.Prime := ⟨hp⟩
  let S := Localization.AtPrime Q
  let _ : IsDiscreteValuationRing S := ChartTransfer.atPrime_dvr S Q hq
  let _ := Module.Free.of_basis (Algebra.TensorProduct.basis S a)
  have e := LocalDefect.transposeTorsion _ _ _ _ (transpose_change a b f g ht S)
  exact ⟨((TorsionBase.atPrime Q f).trans e).trans (TorsionBase.atPrime Q g).symm⟩

omit [IsDedekindDomain R] [CharZero R] [Module.Finite ℤ R] in
include ht in
theorem transpose_rank (K : Type) [Field K] [Algebra R K] :
    finrank K (f.baseChange K).range = finrank K (g.baseChange K).range := by
  let u := Algebra.TensorProduct.basis K a
  let v := Algebra.TensorProduct.basis K b
  let _ := Module.Finite.of_basis u
  let _ := Module.Finite.of_basis v
  have e := LocalDefect.transposeCokernel _ _ _ _ (transpose_change a b f g ht K)
  have he := e.finrank_eq
  have h₁ := Submodule.finrank_quotient_add_finrank (f.baseChange K).range
  have h₂ := Submodule.finrank_quotient_add_finrank (g.baseChange K).range
  rw [finrank_eq_card_basis u] at h₁
  rw [finrank_eq_card_basis v] at h₂
  omega

end OrbitTorsion

end LieVertices

end
end CommutingLifts
