module
public import CommutingLifts.LieVerticesPlaceFormula

/-!
# Field extension and the exact rank over the fraction field, even if the cycle does not split there.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module TensorProduct Higher Dynkin Smith CycleCount
namespace OrbitTorsion

theorem extend_rank {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (K : Type) [Field K] [Algebra F K] (f : Module.End F V) :
    finrank K (f.baseChange K).range = finrank F f.range := by
  let i := f.range.subtype
  obtain ⟨u,hu⟩ := LinearMap.exists_leftInverse_of_injective i
    (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _))
  have h : Function.Injective (i.baseChange K) := by
    have hi : (u.baseChange K).comp (i.baseChange K) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp,hu,LinearMap.baseChange_id]
    exact Function.LeftInverse.injective (g := u.baseChange K) (fun x => LinearMap.congr_fun hi x)
  rw [LinearMap.range_baseChange]
  exact (LinearEquiv.ofInjective (i.baseChange K) h).symm.finrank_eq.trans finrank_baseChange

variable {R : Type} [CommRing R]
    {K : Type} [Field K] [CharZero K] [Algebra R K] (hK : Function.Injective (algebraMap R K))
    {M X : Type} [AddCommGroup M] [Module R M] {n : ℕ} [Fintype X]
    [MulAction (Sn n) X] {ρ : Rep R (Sn n) M} (b : Monomial ρ X)
    (hn : 1 ≤ n) {ξ : K} (hξ : IsPrimitiveRoot ξ n)

include hK hn hξ in
theorem fraction_rank (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] :
    finrank F ((ρ.asAlgebraHom (element R n)).baseChange F).range = count b ξ := by
  let j : F →+* K := IsFractionRing.lift hK
  let _ := j.toAlgebra
  have he : Admissible (base b F) ξ = Admissible b ξ := by
    funext o
    unfold Admissible weight
    rw [← base_coeff]
    change (j (algebraMap R F _) = _) = _
    rw [show ∀ x, j (algebraMap R F x) = algebraMap R K x from IsFractionRing.lift_algebraMap hK]
  rw [← base_element,← extend_rank K,operator_rank (base b F) hn hξ]
  unfold count Good
  rw [he]

end OrbitTorsion

end LieVertices

end
end CommutingLifts
