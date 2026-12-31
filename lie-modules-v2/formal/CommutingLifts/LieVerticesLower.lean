module
public import CommutingLifts.LieVerticesPairClasses

/-!
# The label on each global idempotent is explicit and independent of the local refinement
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual.Model

open Module

variable {K G M H ι : Type} [Field K] [Group G] [Fintype G] {P : Subgroup G}
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [Fintype ι]
    [Group H] [Fintype H] [Fintype (Weyl P)]
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (q : Fibre.Section (Weyl P) H) (hq : q.Elementary p) (w : MonoidAlgebra K H)

local notation "R" => MonoidAlgebra K H

variable (c : Model K P M (Submodule.span (MonoidAlgebra K (Weyl P)) {q.up K w}))
    (d : Parts K G M ι) {κ : ι → Type} [∀ i, Fintype (κ i)]
    (s : ∀ i, Decomposition (localize P (d.p i)) (κ i))
    [StablePowers (Module.End K M)]

variable (T : Type) [AddCommGroup T] [Module (MonoidAlgebra K H) T]

def lower (i : ι) : Submodule R ↥(Submodule.span R {w}) :=
  (q.reduce w (c.onEnd (localize P (d.p i)))).range

abbrev Labeled := {x : d.Occurs P // Nonempty (lower q w c d x.val ≃ₗ[R] T)}

theorem lower_eq (x : (small q hq w c d s).Projects) :
    (small q hq w c d s).summand x.val =
      lower q w c d (descent q hq w c d s x).val := by
  obtain ⟨⟨i,j⟩,hj⟩ := x
  have hv := (q.project_projective w hq (c.actualParts d s) _).mp hj
  have he := (c.piece_vertex d s i j hv).2
  change (q.reduce w (c.onEnd ((s i).p j))).range = lower q w c d i
  rw [he]
  rfl

include hq in
theorem lower_projective (x : d.Occurs P) :
    Projective R (lower q w c d x.val) := by
  have hp := local_primitive (d.prim x.val) ((d.vertex_iff P _).mp x.property)
  have hv := (d.vertex_iff P x.val).mp x.property
  have hu := (c.projective hp.idem).mpr hv.in_norm
  let B := MonoidAlgebra K (Weyl P)
  have hx := primitive_map (B := End B ↥(Submodule.span B {q.up K w})) c.onEnd hp
  have e := q.projective_iff w hq (e := c.onEnd (localize P (d.p x.val)))
    hx
  exact e.mpr hu

omit [Fintype H] in
include hq in
theorem lower_indecomp (x : d.Occurs P) :
    Indecomposable R (lower q w c d x.val) := by
  have hp := local_primitive (d.prim x.val) ((d.vertex_iff P _).mp x.property)
  have hl := q.reduce_primitive w hq (primitive_map c.onEnd hp)
  exact (Retract.ofIdem hl.idem).primitive.mp hl

def label_count [Projective R T] :
    (small q hq w c d s).Copies T ≃ Labeled q w c d T := by
  let a := small q hq w c d s
  let e : {i : a.Projects // Nonempty (a.summand i.val ≃ₗ[R] T)} ≃ a.Copies T :=
    Equiv.subtypeSubtypeEquivSubtype (p := fun i => Projective R (a.summand i))
      (q := fun i => Nonempty (a.summand i ≃ₗ[R] T)) (fun ⟨b⟩ =>
      Projective.of_split b.toLinearMap b.symm.toLinearMap
        (LinearMap.ext fun x => b.symm_apply_apply x))
  refine e.symm.trans ((descent q hq w c d s).subtypeEquiv ?_)
  intro x
  rw [← lower_eq q hq w c d s x]

end Actual.Model

end LieVertices

end
end CommutingLifts
