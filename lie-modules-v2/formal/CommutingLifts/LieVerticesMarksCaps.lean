module
public import CommutingLifts.LieVerticesMarksSource

/-!
# Recovering the exact number of full-vertex summands directly from the mark table
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction
open Flags Flags.Symmetry Flags.Flat Flags.Flat.Shift Flags.Partition Counting

namespace Marks

variable {G X K : Type} [Group G] [Fintype G] [MulAction G X] [Field K]
    {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {Q : ι → Subgroup G}
    {M : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]

theorem caps {y : ℕ → ℕ} [FiniteDimensional K M] (d : Parts K G M ι)
    (ht : Supported (⊤ : Subgroup G) X p)
    (hv : ∀ i, Vertex K (Q i) (d.summand i))
    (h : Copies p X Q y) :
    Fintype.card (d.Occurs ⊤) = y (height p G) := by
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  have chk (i : ι) : Vertex K (⊤ : Subgroup G) (d.summand i) ↔ Q i = ⊤ := by
    refine ⟨fun hi => ?_,fun e => e ▸ hv i⟩
    by_contra ne
    have hc := Small.vertex_card_eq (d.prim i).idem
      ((d.vertex_iff _ i).mp (hv i)) ((d.vertex_iff _ i).mp hi)
    exact (height_lt ht (lt_top_iff_ne_top.mpr ne)).ne (congrArg (Nat.log p) hc)
  have hn : nextLevel p X (⊤ : Subgroup G) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro V hV
    have hn := height_next hV
    rw [top_unique (mem_nextLevel.mp hV).2.1] at hn
    omega
  have he := h.one_step (fun i => supported_down ht le_top) ht
  rw [hn,card_empty,mul_zero,zero_mul,add_zero,full_weyl ht,Subgroup.index_top,
    one_mul,top_level] at he
  rw [he]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight fun i => (chk i).trans (conjugate_eq ht).symm

end Marks

end LieVertices

end
end CommutingLifts
