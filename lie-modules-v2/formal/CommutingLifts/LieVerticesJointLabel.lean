module
public import CommutingLifts.LieVerticesJointTrace

/-!
# Comparing intrinsic labels through a common ambient complex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction Actual ChainPass Matrix MulAction
namespace Joint

variable {G X Y Z K : Type} [Group G] [Field K]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

variable {A : Data G K X} {B : Data G K Y} {C : Data G K Z}

open LocalBasis
variable {P : Subgroup G} [MulAction P X] [MulAction P Y]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
    (a : Based P A.ρ) (b : Based P B.ρ)

open Cancellation
variable [Fintype G]
variable {m : Subgroup P → ℤ}
    {c : Model K P A.space (A.below hp a).space}
    {u : Model K P B.space (B.below hp b).space}
    {U : Type} [AddCommGroup U] [Module (MonoidAlgebra K G) U]

theorem move_label (hh : At P A m) (hc : Coherent hp a c) (hu : Coherent hp b u)
    (s : Section A B) (t : Retract (MonoidAlgebra K G) A.space U) :
    Nonempty (u.label (s.retract.comp t) ≃ₗ[MonoidAlgebra K (Weyl P)] c.label t) := by
  let t₀ := Retract.ofIdem (((s.retract.comp t).projector_idem.map (localize P)).map u.onEnd)
  let t₁ := (s.below hp a b).retract.comp
    (Retract.ofIdem ((t.projector_idem.map (localize P)).map c.onEnd))
  have he : t₀.proj = t₁.proj := move_projector hp a b hh hc hu s t
  apply (t₀.same t₁).mp
  rw [he]
  exact ⟨t₁.proj,t₁.proj,t₁.idem.eq,t₁.idem.eq⟩

variable [MulAction P Z] (d : Based P C.ρ) {V : Type}
  [AddCommGroup V] [Module (MonoidAlgebra K G) V]
  [Module K U] [IsScalarTower K (MonoidAlgebra K G) U]
  [Module K V] [IsScalarTower K (MonoidAlgebra K G) V]

include d in
theorem common (hA : At P A m) (hB : At P B m) (hC : At P C m)
    (hc : Coherent hp a c) (hu : Coherent hp b u)
    (s : Section A C) (t : Section B C)
    (r : Retract (MonoidAlgebra K G) A.space U)
    (l : Retract (MonoidAlgebra K G) B.space V)
    (hr : Indecomposable (MonoidAlgebra K G) U) (hl : Indecomposable (MonoidAlgebra K G) V)
    (vr : Vertex K P U) (vl : Vertex K P V) :
    Nonempty (c.label r ≃ₗ[MonoidAlgebra K (Weyl P)] u.label l) ↔
      Nonempty (U ≃ₗ[MonoidAlgebra K G] V) := by
  have : FiniteDimensional K C.space := Module.Finite.of_surjective
    C.h.asModuleEquiv.symm.toLinearMap C.h.asModuleEquiv.symm.surjective
  let _ : StablePowers (End K C.space) := StablePowers.finite_dimension K _
  obtain ⟨v,hv⟩ := get hp d hC
  obtain ⟨e⟩ := move_label hp a d hA hc hv s r
  obtain ⟨f⟩ := move_label hp b d hB hu hv t l
  rw [← v.label_same (s.retract.comp r) (t.retract.comp l) hr hl vr vl]
  exact ⟨fun ⟨z⟩ => ⟨(e.trans z).trans f.symm⟩,fun ⟨z⟩ => ⟨(e.symm.trans z).trans f⟩⟩

end Joint

end LieVertices

end
end CommutingLifts
