module

public import CommutingLifts.LieVerticesHigherCosetTransfer

/-!
# Local endomorphism rings of cyclic factors
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R M U V N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N]

/-- The exchange property needed in one step of diagonal elimination. -/
def LocalEnd (R U : Type) [CommRing R] [AddCommGroup U] [Module R U] : Prop :=
  ∀ f : U →ₗ[R] U, Function.Bijective f ∨
    Function.Bijective ((LinearMap.id : U →ₗ[R] U) - f)

theorem cyclicEnd (q : R) (f : Reduction q R →ₗ[R] Reduction q R) :
    ∃ r : R, ∀ x, f x = r • x := by
  obtain ⟨r,hr⟩ := quotient_onto q (f (quotientMap (A := R) q 1))
  refine ⟨r,?_⟩
  intro x
  obtain ⟨a,rfl⟩ := quotient_onto q x
  have he : quotientMap (A := R) q a = a • quotientMap (A := R) q (1 : R) := by rw [← map_smul,smul_eq_mul,mul_one]
  rw [he,map_smul,← hr,smul_comm]
  exact congrArg (a • ·) (by rw [← map_smul,smul_eq_mul,mul_one])

theorem local_cyclic [IsLocalRing R] (q : R) : LocalEnd R (Reduction q R) := by
  intro f
  obtain ⟨r,hr⟩ := cyclicEnd q f
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self r with h|h
  · left
    rw [show (⇑f) = fun x => r • x from funext hr]
    exact h.smul_bijective
  right
  let g : Reduction q R →ₗ[R] Reduction q R := (LinearMap.id : Reduction q R →ₗ[R] Reduction q R) - f
  have he (x : Reduction q R) : g x = (1-r) • x := by
    change x - f x = _
    rw [hr,sub_smul,one_smul]
  change Function.Bijective g
  rw [show (⇑g) = fun x => (1-r) • x from funext he]
  exact h.smul_bijective

end
end CommutingLifts.LieVertices.Higher
