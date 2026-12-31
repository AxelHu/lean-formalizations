module

public import CommutingLifts.LieVerticesMapLiftTensorLift

/-!
# Equivariant change of coefficients on products and conjugation representations
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

variable {G A B V W K : Type} [Group G] [Field K]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    [Free ℤ A] [Module.Finite ℤ A] [Free ℤ B] [Module.Finite ℤ B]
    {ρ : Representation ℤ G A} {σ : Representation ℤ G B}
    {τ : Representation K G V} {υ : Representation K G W}
    {a : A →ₗ[ℤ] V} {b : B →ₗ[ℤ] W} (ha : Change ρ τ a) (hb : Change σ υ b)

include ha hb in
theorem Change.prod : Change (ρ.prod σ) (τ.prod υ) (a.prodMap b) :=
  ⟨MapLift.prod ha.toExtension hb.toExtension,
    fun g x => Prod.ext (ha.move g x.1) (hb.move g x.2)⟩

include ha hb in
/-- On the full Hom space this is equivariance for conjugation.
No comparison of invariant-space dimensions is used. -/
theorem Change.linHom :
    Change (ρ.linHom σ) (τ.linHom υ) (maps ha.toExtension b) := by
  refine ⟨extension_maps ha.toExtension hb.toExtension,?_⟩
  intro g u
  apply map_ext ha.toExtension
  intro x
  rw [maps_apply,Representation.linHom_apply,Representation.linHom_apply]
  simp only [LinearMap.comp_apply,← ha.move,maps_apply,hb.move]

end
end CommutingLifts.LieVertices.MapLift
