module
public import CommutingLifts.LieVerticesMarksRows
public import CommutingLifts.LieVerticesCounting

/-!
# The actual mark table and closed multiplicity formula for every restriction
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
open Counting

structure Table (p : ℕ) [Fact p.Prime] (Q : ι → Subgroup T) : Prop where
  vertex : ∀ i, Vertex K (Q i) (d.summand i)
  free : ∀ i, Supported (Q i) (Letter n) p
  induction : ∀ i, ∃ h : Source.Elementary (Q i) p, Whole K (Q i) (d.summand i) (h.affine K)
  copies : Copies p (Letter n) Q (localSize p n)

include gp r in
theorem table (hn : 1 ≤ n) : ∃ Q, Table d p Q := by
  obtain ⟨Q,hv,hs,ht,ha⟩ := lists gp r d hn
  refine ⟨Q,hv,hs,ht,?_⟩
  intro V hV
  obtain ⟨hd,he⟩ := row K hn hV
  rw [localSize,orbitFactor,ite_eq_left hd,← he]
  exact row_sum gp r d hn V _ (fun i => ha i V)

variable {Q : ι → Subgroup T} {d}
omit [CharP K p] in
theorem Table.multiplicity (a : Table d p Q) {V : Subgroup T} (hv : Supported V (Letter n) p) :
    Counting.multiplicity Q V =
      (localSize p n (height p V) -
        (p-1) * (nextLevel p (Letter n) V).card * localSize p n (height p V + 1)) /
        Nat.card (Weyl V) :=
  a.copies.quotient a.free hv

omit [CharP K p] in
theorem Table.size_of (a : Table d p Q) (i : ι) :
    finrank K (d.summand i) = (Q i).index * size p (height p (Q i)) := by
  obtain ⟨h,ht⟩ := a.induction i
  let : FiniteDimensional K (h.affine K) :=
    Module.Finite.of_injective (h.rep K).asModuleEquiv.toLinearMap (h.rep K).asModuleEquiv.injective
  rw [ht.dimension,h.dimension]
  rfl

end Marks

end LieVertices

end
end CommutingLifts
