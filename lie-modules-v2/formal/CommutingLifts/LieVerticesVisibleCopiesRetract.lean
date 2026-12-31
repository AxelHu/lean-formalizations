module

public import CommutingLifts.LieVerticesVisibleCopiesSplit

/-!
# The actual power summand on restriction to the subgroup
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Green
noncomputable section

open Actual Finset MulAction Module
open scoped Classical

variable (K : Type) [Field K] {G M S ι : Type} [Group G] (P : Subgroup G)
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    (f : invariantRing (N P) (End K M)) (hf : IsIdempotentElem f)
    (e : f.val.range ≃ₗ[K] (ι → S))
    (he : ∀ (g : P) (x y : f.val.range), y.val = MonoidAlgebra.of K G g.val • x.val →
      ∀ i, e y i = MonoidAlgebra.of K P g • e x i)
variable [IsScalarTower K (MonoidAlgebra K P) S]
    {U : Type} [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K P) U]
    [IsScalarTower K (MonoidAlgebra K P) U] (c : Restriction K P M U)

/-- A splitting by group-algebra maps on any realization of the restricted module. -/
def copiesRetract : Retract (MonoidAlgebra K P) U (ι → S) :=
  let a := c.iso.symm.toLinearMap.comp (copyWrite K P f e)
  let b := (copyRead K P f e).comp c.iso.toLinearMap
  { i := { a.toAddMonoidHom with
      map_smul' := linear_of_generators a (by
        intro g x
        change c.iso.symm (copyWrite K P f e (MonoidAlgebra.of K P g • x)) =
          MonoidAlgebra.of K P g • c.iso.symm (copyWrite K P f e x)
        rw [copyWrite_act K P f hf e he, c.back]) }
    r := { b.toAddMonoidHom with
      map_smul' := linear_of_generators b (by
        intro g u
        change copyRead K P f e (c.iso (MonoidAlgebra.of K P g • u)) =
          MonoidAlgebra.of K P g • copyRead K P f e (c.iso u)
        rw [c.equivariant, copyRead_act K P f e he]) }
    left := fun x => by
      change copyRead K P f e (c.iso (c.iso.symm (copyWrite K P f e x))) = x
      rw [LinearEquiv.apply_symm_apply, copyRead_write K P f hf e] }

theorem copiesRetract_apply (u : U) :
    (copiesRetract K P f hf e he c).projector.val u = c.iso.symm (f.val (c.iso u)) := by
  change c.iso.symm (copyWrite K P f e (copyRead K P f e (c.iso u))) = _
  rw [copyWrite_read]

/-- Transporting the sum of coordinate projectors gives precisely the original idempotent. -/
theorem copiesRetract_transport :
    fixedTransport P c.iso.conjRingEquiv c.end_action
      (copiesRetract K P f hf e he c).projector = down P f := by
  apply Subtype.ext
  rw [fixedTransport_val]
  apply LinearMap.ext
  intro x
  change c.iso ((copiesRetract K P f hf e he c).projector.val (c.iso.symm x)) = f.val x
  rw [copiesRetract_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end
end CommutingLifts.LieVertices.Green
