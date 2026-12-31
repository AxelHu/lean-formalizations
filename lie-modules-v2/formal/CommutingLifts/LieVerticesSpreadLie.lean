module
public import CommutingLifts.LieVerticesSpreadAlgebra

/-!
# The Lie ideal over every commutative ring is the base change of the integral Lie ideal.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin MonoidAlgebra Submodule
namespace Spread

variable (R : Type) [CommRing R] {n p : ℕ} [Fact p.Prime]

def toLie (n : ℕ) : integralLie n →ₗ[ℤ] ideal (element R n) :=
  ((coeff R _).comp (integralLie n).subtype).codRestrict
    ((ideal (element R n)).restrictScalars ℤ) (by
      rintro ⟨_,x,rfl⟩
      exact ⟨_,coeff_right R n x⟩)

theorem toLie_move (g : Sn n) (x : integralLie n) :
    toLie R n (lieRep ℤ n g x) = lieRep R n g (toLie R n x) := by
  apply Subtype.ext
  change group R _ (of ℤ _ g * x.val) = of R _ g * group R _ x.val
  rw [map_mul,of_group]

theorem lie_spans (n : ℕ) : ⊤ ≤ span R (Set.range (toLie R n)) := by
  let f := (right (element R n)).rangeRestrict
  let S := span R (Set.range (toLie R n))
  have h : (⊤ : Submodule R (A R (Sn n))) ≤ S.comap f := by
    apply (group_spans R _).trans
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact subset_span (s := Set.range (toLie R n))
      ⟨(right (element ℤ n)).rangeRestrict x,Subtype.ext (coeff_right R n x).symm⟩
  rintro ⟨_,x,rfl⟩ _
  exact h (mem_top (x := x))

theorem lie_base (hn : 1 ≤ n) : IsBaseChange R (toLie R n) := by
  obtain ⟨_,s⟩ := (integralLie n).smithNormalForm (MonoidAlgebra.basis (Sn n) ℤ)
  exact restriction_base s (ideal (element R n)).subtype (fun _ => rfl)
    (group_base R _) (lattice_saturated hn) (lie_spans R n)

end Spread

end LieVertices

end
end CommutingLifts
