module

public import CommutingLifts.LieVerticesSmallRows
public import CommutingLifts.LieVerticesPairRank

/-!
# Realizing a row by the comparison and descent functors

Given a local model with an elementary kernel, the row comparison
is constructed by refining every localized projector and then
descending. For disjoint pairs in characteristic two the existing
word comparison supplies the entire model.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Actual Module

namespace Row

variable {K G M ι : Type} [Field K] [Group G] [Fintype G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [Fintype ι] {p m : ℕ} [Fact p.Prime] [CharP K p] {P : Subgroup G}

local notation "B" => MonoidAlgebra K (Weyl P)

theorem of_model [FiniteDimensional K M] (D : Parts K G M ι)
    (q : Fibre.Section (Weyl P) (Sn m)) (hq : q.Elementary p)
    (c : Model K P M (Submodule.span B {q.up K (omegaElement K m)})) :
    Row K m (D.Occurs P) := by
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  let : Fintype (Weyl P) := Fintype.ofFinite _
  let Y := Submodule.span B {q.up K (omegaElement K m)}
  let : FiniteDimensional K B := Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  let : FiniteDimensional K Y := Module.Finite.of_injective (Y.subtype.restrictScalars K)
    Y.subtype_injective
  obtain ⟨κ,fκ,⟨s⟩⟩ := c.refinement D
  exact ⟨Σ i, κ i,inferInstance,Model.small q hq (omegaElement K m) c D s,
    ⟨Model.descent q hq (omegaElement K m) c D s⟩⟩

/-- A nontrivial idempotent in the local norm ideal from one small
projective summand and decomposability of the whole small ideal. -/
theorem norm_obstruction [FiniteDimensional K M] (D : Parts K G M ι)
    (q : Fibre.Section (Weyl P) (Sn m)) (hq : q.Elementary p)
    (c : Model K P M (Submodule.span B {q.up K (omegaElement K m)}))
    (hp : HasProjective (lie K m)) (hd : Decomposable (GroupRing K m) (lie K m)) :
    ∃ z : localRing P (End K M), InNorm z ∧ IsIdempotentElem z ∧ z ≠ 0 ∧ z ≠ 1 := by
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  let : Fintype (Weyl P) := Fintype.ofFinite _
  obtain ⟨⟨i,hi⟩⟩ := (of_model D q hq c).present.mpr hp
  have hv := (D.vertex_iff P i).mp hi
  have hz := local_primitive (D.prim i) hv
  refine ⟨_,hv.in_norm,hz.idem,hz.nonzero,?_⟩
  intro he
  have hu := q.reduce_primitive (omegaElement K m) hq (primitive_map c.onEnd hz)
  rw [he,map_one,map_one] at hu
  exact (primitive_one_iff.mp hu).2 hd

end Row

theorem pair_row {K ι : Type} [Field K] [CharP K 2] [Fintype ι] {n m : ℕ}
    {P : Subgroup (Sn n)} {z : Sn n} (F : Word.Frame P z m)
    (D : Parts K (Sn n) (lie K n) ι) : Row K m (D.Occurs P) := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  exact Row.of_model D F.quotient F.elementary (F.comparison K)

end
end CommutingLifts.LieVertices.Small
