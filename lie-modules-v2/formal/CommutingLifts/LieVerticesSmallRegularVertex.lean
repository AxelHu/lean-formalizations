module

public import CommutingLifts.LieVerticesSmallRegularFlags
public import CommutingLifts.LieVerticesSmallThinRows

/-!
# Exactly one occurrence at every regular elementary abelian subgroup

A nonzero localized identity detects one nonzero localized
primitive projector. The fixed coset test places its vertex
order above the order of the regular subgroup. Freeness gives the
opposite inequality. The dimension estimate gives multiplicity one.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition Actual Module MulAction

namespace Bounds

section Visible

variable {G A : Type} [Group G] [Fintype G] [Ring A] [MulSemiringAction G A]
    {e : invariantRing G A} {P Q : Subgroup G}

theorem visible_order (h : localize P e ≠ 0) (hq : Traced Q e) :
    Nat.card P ≤ Nat.card Q := by
  obtain ⟨q,hq⟩ : ∃ q : G ⧸ Q, q ∈ fixedPoints P (G ⧸ Q) := by
    by_contra! h'
    exact h (killed_transfer Q h' hq)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  have hm (u : P) : g⁻¹ * u.val * g ∈ Q := by
    rw [mul_assoc]
    exact QuotientGroup.eq.mp (hq u).symm
  let f (u : P) : Q := ⟨_,hm u⟩
  exact Nat.card_le_card_of_injective f (fun x y he =>
    Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val he))))

theorem visible_part {ι : Type} [Fintype ι] (d : Decomposition (1 : invariantRing G A) ι)
    (P : Subgroup G) [Nontrivial (Brauer P A)] :
    ∃ i, localize P (d.p i) ≠ 0 := by
  have h : ∑ i, localize P (d.p i) ≠ 0 := by
    rw [← map_sum,d.total,map_one]
    exact fun he => (one_ne_zero (α := Brauer P A)) (congrArg Subtype.val he)
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,hi⟩

end Visible

variable {K ι : Type} [Field K] [Fintype ι] {n p : ℕ}
    [Fact p.Prime] [CharP K p] {P : Subgroup (Sn n)}
    (D : Parts K (Sn n) (lie K n) ι)

theorem regular_occurs (grp : IsPGroup p P) (hs : Supported P (Letter n) p)
    (ha : Nat.card P = n) : Nonempty (D.Occurs P) := by
  have hn : 1 ≤ n := ha ▸ (Nat.card_pos (α := P))
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  let : Nontrivial (localRep K grp).asModule := local_nonzero grp K hs ha
  obtain ⟨c⟩ := lie_model K grp hn
  let : Nontrivial (Brauer P (End K (lie K n))) := c.iso.symm.injective.nontrivial
  obtain ⟨i,hi⟩ := visible_part D P
  obtain ⟨Q,hv⟩ := exists_vertex (D.prim i)
  have hq := vertex_p_group p (D.prim i).idem hv
  have hs' := necessary K hq hn (D.summandRet i) (D.indecomp i) ((D.vertex_iff _ i).mpr hv)
  have he : Nat.card P = Nat.card Q := le_antisymm (visible_order hi hv.1)
    ((Nat.le_of_dvd hn (FreeAction.order_divides hs')).trans ha.ge)
  obtain ⟨g,hg⟩ := FreeAction.conjugate hs hs' he
  exact ⟨i,(D.vertex_iff P i).mpr (vertex_conjugate g hg (D.prim i) hv)⟩

theorem regular_once (hs : Supported P (Letter n) p) (ha : Nat.card P = n) :
    Fintype.card (D.Occurs P) = 1 := by
  have hn : 1 ≤ n := ha ▸ (Nat.card_pos (α := P))
  have ht : Nat.card (Index P (Letter n)) = 1 :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos
      ((FreeAction.orbit_product hs).trans (ha.symm.trans (mul_one _).symm))
  have grp : IsPGroup p P := fun g => ⟨1,by rw [pow_one,hs.2.1]⟩
  exact le_antisymm
    (Fintype.card_le_one_iff_subsingleton.mpr (thin_unique D grp hn hs ht (by decide)))
    (Fintype.card_pos_iff.mpr (regular_occurs D grp hs ha))

end Bounds

end
end CommutingLifts.LieVertices.Small
