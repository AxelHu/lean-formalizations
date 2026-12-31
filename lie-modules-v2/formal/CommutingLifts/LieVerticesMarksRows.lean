module
public import CommutingLifts.LieVerticesMarksRow

/-!
# Identification and marking of all actual primitive summands on any p-subgroup
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Dynkin
open Flags Flags.Symmetry Flags.Partition Flags.Partition.Normal Small.Bounds
open scoped Flags.Partition

namespace Marks
open Flags.Flat Flags.Flat.Shift
variable {K : Type} [Field K] {n p : ℕ} [Fact p.Prime] [CharP K p] {T : Subgroup (Sn n)}
    {M : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K T) M]
    [IsScalarTower K (MonoidAlgebra K T) M] {ι : Type} [Fintype ι]
    (gp : IsPGroup p T) (r : Restriction K T (lie K n) M) (d : Parts K T M ι)

include gp r in
theorem lists (hn : 1 ≤ n) :
    ∃ Q : ι → Subgroup T, (∀ i, Vertex K (Q i) (d.summand i)) ∧
      (∀ i, Supported (Q i) (Letter n) p) ∧
      (∀ i, ∃ h : Source.Elementary (Q i) p, Whole K (Q i) (d.summand i) (h.affine K)) ∧
      ∀ (i : ι) (V : Subgroup T), Value K V (d.summand i)
        (Nat.card (fixedPoints V (T ⧸ Q i)) * size p (height p (Q i) - height p V)) := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : FiniteDimensional K M := Module.Finite.of_injective r.iso.toLinearMap r.iso.injective
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  choose Q hQ using fun i => Small.exists_vertex (d.prim i)
  have hv := fun i => (d.vertex_iff (Q i) i).mpr (hQ i)
  refine ⟨Q,hv,?_⟩
  let x : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let e := matchRestriction r (Source.realized K gp hn).some
  have hn' := fun i => part_induction gp x
    ((Source.usingIso e).comp (d.summandRet i)) (d.indecomp i) (hv i)
  choose h ht using fun i => (hn' i).2
  have hw := fun i => whole gp (h i) (d.indecomp i) (ht i)
  exact ⟨fun i => (hn' i).1,fun i => ⟨h i,(hw i).1⟩,fun i => (hw i).2⟩

include gp r in
theorem row_sum (hn : 1 ≤ n) (V : Subgroup T)
    (a : ι → ℕ) (h : ∀ i, Value K V (d.summand i) (a i)) :
    finrank K (fixedH K V (Letter n)) = ∑ i, a i := by
  let x : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let e := matchRestriction r (Source.realized K gp hn).some
  obtain ⟨c⟩ := Partition.comparison (gp.to_subgroup V) x K
  exact ((part_value gp K x V).identify c.iso).symm.trans (((add d a h).change e).identify c.iso)

end Marks

end LieVertices

end
end CommutingLifts
