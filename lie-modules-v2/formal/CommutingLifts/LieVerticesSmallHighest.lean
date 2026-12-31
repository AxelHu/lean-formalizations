module

public import CommutingLifts.LieVerticesSmallPositiveFlags
public import CommutingLifts.LieVerticesSmallCopies

/-!
# The maximal rank always occurs

Nonzero Brauer endomorphisms detect support on a subgroup, which
in general need not be a vertex. At maximal elementary rank the
order bound forces a detected vertex to be conjugate to the given
subgroup. This does not require a projective label calculation.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition Actual Module

variable {K ι : Type} [Field K] [Fintype ι] {n d m p : ℕ}
    [hp : Fact p.Prime] [CharP K p] {P : Subgroup (Sn n)}

namespace Bounds

theorem brauer_support (K : Type) [Field K] [CharP K p] (hn : 1 ≤ n) (grp : IsPGroup p P) :
    Nontrivial (Brauer P (End K (lie K n))) ↔ Supported P (Letter n) p := by
  constructor
  · intro h
    by_contra h'
    let := lie_zero K grp hn h'
    obtain ⟨x,y,hxy⟩ := h.exists_pair_ne
    exact hxy (Subsingleton.elim x y)
  · intro hs
    let : Nontrivial (localRep K grp).asModule := supported_nonzero grp K hs hn
    obtain ⟨c⟩ := lie_model K grp hn
    exact c.iso.symm.injective.nontrivial

theorem highest_occurs (D : Parts K (Sn n) (lie K n) ι)
    (hm : 1 ≤ m) (hpm : ¬p ∣ m) (hn : n = p^d*m)
    (hs : Supported P (Letter n) p) (ha : Nat.card P = p^d) : Nonempty (D.Occurs P) := by
  have hpos : 1 ≤ n := hn.symm ▸ Nat.mul_pos (pow_pos hp.out.pos _) hm
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  let : Nontrivial (Brauer P (End K (lie K n))) :=
    (brauer_support K hpos (IsPGroup.of_card ha)).mpr hs
  obtain ⟨i,hi⟩ := visible_part D P
  obtain ⟨Q,hv⟩ := exists_vertex (D.prim i)
  have hq := vertex_p_group p (D.prim i).idem hv
  have hs' := necessary K hq hpos (D.summandRet i) (D.indecomp i) ((D.vertex_iff _ i).mpr hv)
  obtain ⟨a,ha'⟩ := hq.exists_card_eq
  have hhi := rank_bound hp.out hpm hn (a := a) (ha' ▸ FreeAction.order_divides hs')
  have he : Nat.card P = Nat.card Q := by
    apply le_antisymm (visible_order hi hv.1)
    rw [ha,ha']
    exact pow_le_pow_right₀ hp.out.one_le hhi
  obtain ⟨g,hg⟩ := FreeAction.conjugate hs hs' he
  exact ⟨i,(D.vertex_iff P i).mpr (vertex_conjugate g hg (D.prim i) hv)⟩

end Bounds

theorem highest_vertex (D : Parts K (Sn n) (lie K n) ι)
    (hm : 1 ≤ m) (hpm : ¬p ∣ m) (hn : n = p^d*m) :
    ∃ (Q : Subgroup (Sn n)) (i : ι), Supported Q (Letter n) p ∧ Nat.card Q = p^d ∧
      Vertex K Q (D.summand i) := by
  obtain ⟨Q,hs,ha⟩ := FreeAction.free_copies hm hn
  obtain ⟨i,hi⟩ := Bounds.highest_occurs D hm hpm hn hs ha
  exact ⟨Q,i,hs,ha,hi⟩

end
end CommutingLifts.LieVertices.Small
