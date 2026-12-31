module
public import CommutingLifts.LieVerticesSupportCriterion
public import CommutingLifts.LieVerticesSmallHighest

/-!
# The downward closure theorem and the exact Lie support, including zero homology.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual MulAction FlagAction
namespace Support

variable {K G M : Type} [Field K] [Group G] [Fintype G] [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    {P Q : Subgroup G} (p : ℕ) [Fact p.Prime] [CharP K p]

local notation "A" => End K M
variable {e : invariantRing G (End K M)}

variable {ι : Type} [Fintype ι]

theorem local_module [FiniteDimensional K M] (d : Parts K G M ι)
    (perm : ∀ Q : Subgroup G, IsPGroup p Q → EndoPermutation K Q M)
    {Y : Type} [AddCommGroup Y] [Module K Y]
    (c : Brauer P (End K M) ≃+* End K Y) :
    Nontrivial Y ↔ ∃ i Q, P ≤ Q ∧ Vertex K Q (d.summand i) := by
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  rw [← maximal p d perm P]
  constructor
  · intro h
    exact c.symm.injective.nontrivial
  · intro h
    by_contra hn
    have := not_nontrivial_iff_subsingleton.mp hn
    obtain ⟨x,y,hxy⟩ := h.exists_pair_ne
    exact hxy (c.injective (Subsingleton.elim (c x) (c y)))

open Dynkin Flags.Partition
open _root_.CommutingLifts.LieVertices.Small

theorem lie_support {n : ℕ} (hn : 1 ≤ n) (P : Subgroup (Sn n))
    (d : Parts K (Sn n) (lie K n) ι) :
    Supported P (Letter n) p ↔ ∃ i Q, P ≤ Q ∧ Vertex K Q (d.summand i) := by
  let : FiniteDimensional K ((lie K n) : Type) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  have hv := maximal p d (fun _ h => Flags.Partition.endo K h hn) P
  constructor
  · intro hs
    exact hv.mp ((Bounds.brauer_support K hn (Counting.elementary hs).pgroup).mpr hs)
  · rintro ⟨i,Q,h,hv⟩
    have hq := vertex_p_group p (d.prim i).idem ((d.vertex_iff Q i).mp hv)
    apply (Bounds.brauer_support K hn (hq.to_le h)).mp
    exact (maximal p d (fun _ hg => Flags.Partition.endo K hg hn) P).mpr ⟨i,Q,h,hv⟩

end Support

end LieVertices

end
end CommutingLifts
