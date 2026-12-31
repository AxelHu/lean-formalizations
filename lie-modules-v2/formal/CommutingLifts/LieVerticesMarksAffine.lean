module
public import CommutingLifts.LieVerticesMarksSlope
public import CommutingLifts.LieVerticesCounting

/-!
# Affine sources for all summands of a system with local degree slope minus one
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction
namespace Box.System

variable {G X K : Type} [Group G] [Field K] [Fintype X] [MulAction G X]
    (a : System G K X) {T : Subgroup G} [DecidableEq X]
    {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype G] {k : ℤ}

open Flags Flags.Symmetry Flags.Flat Flags.Flat.Shift

variable {U : Type} [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]

omit [Fact p.Prime] [CharP K p] [Fintype G] in
theorem space_finite : FiniteDimensional K a.space :=
  Module.Finite.of_injective a.rep.asModuleEquiv.toLinearMap a.rep.asModuleEquiv.injective

theorem affine_induction (e : Source.Elementary T p) (h : a.Slope p k)
    (r : Retract (MonoidAlgebra K G) a.space U)
    (hi : Indecomposable (MonoidAlgebra K G) U) (hv : Vertex K T U) :
    InInduction K T U (e.affine K) := by
  let c := Restriction.canonical K T U
  let : FiniteDimensional K a.space := a.space_finite
  let : FiniteDimensional K U := Module.Finite.of_injective (r.i.restrictScalars K)
    (Function.LeftInverse.injective r.left)
  let : FiniteDimensional K (Restriction.restrict K T U) := Module.Finite.of_injective
    c.iso.toLinearMap c.iso.injective
  refine (c.named ?_ hi hv).2
  intro W t hw ht
  exact (a.cut T).affine_top e (Slope.cut a h T) (((a.cut_rep T).some.take c r).comp t) hw ht

theorem affine_sum (e : Source.Elementary G p) (h : a.Slope p k)
    {ι : Type} [Fintype ι] (d : Parts K G a.space ι) :
    ∃ Q : ι → Subgroup G, (∀ i, Vertex K (Q i) (d.summand i)) ∧
      (∀ i, ∃ h : Source.Elementary (Q i) p, Marks.Whole K (Q i) (d.summand i) (h.affine K)) ∧
      ∀ (i : ι) (V : Subgroup G), Marks.Value K V (d.summand i)
        (Nat.card (fixedPoints V (G ⧸ Q i)) * size p (height p (Q i) - height p V)) := by
  let : FiniteDimensional K a.space := a.space_finite
  let : StablePowers (End K a.space) := StablePowers.finite_dimension K _
  choose Q hQ using fun i => Small.exists_vertex (d.prim i)
  have hv := fun i => (d.vertex_iff (Q i) i).mpr (hQ i)
  let b (i : ι) := Counting.elementary
    (Counting.supported_down (Counting.supported_regular e) (le_top : Q i ≤ ⊤))
  have hw := fun i => Marks.whole e.pgroup (b i) (d.indecomp i)
    (a.affine_induction (b i) h (d.summandRet i) (d.indecomp i) (hv i))
  exact ⟨Q,hv,fun i => ⟨b i,(hw i).1⟩,fun i => (hw i).2⟩

end Box.System

end LieVertices

end
end CommutingLifts
