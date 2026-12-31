module

public import CommutingLifts.LieVerticesSmallRegularAction

/-!
# A transitive vertex occurs exactly once in prime-power degree

The count is over actual indices of the decomposition. Different
conjugate subgroups realizing a vertex of the same summand are
therefore not counted again.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition Actual Module MulAction

variable {K ι : Type} [Field K] [Fintype ι] {n d p : ℕ}

theorem transitive_iff_order {P : Subgroup (Sn n)} (hn : 1 ≤ n)
    (hs : Supported P (Letter n) p) : IsPretransitive P (Letter n) ↔ Nat.card P = n := by
  rw [pretransitive_iff_subsingleton_quotient]
  change Subsingleton (Index P (Letter n)) ↔ _
  have h := FreeAction.orbit_product hs
  constructor
  · intro hu
    let u : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
    have ht := Fintype.card_eq_one_iff.mpr (show ∃ x : Index P (Letter n), ∀ y, y = x
      from ⟨Flags.Partition.label P u,fun _ => hu.elim _ _⟩)
    rwa [Nat.card_eq_fintype_card (α := Index P (Letter n)),ht,mul_one] at h
  · intro ha
    have ht : Nat.card (Index P (Letter n)) = 1 :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos (h.trans (ha.symm.trans (mul_one _).symm))
    rw [Nat.card_eq_fintype_card] at ht
    exact Fintype.card_le_one_iff_subsingleton.mp ht.le

variable (D : Parts K (Sn n) (lie K n) ι)

def TransitiveVertex (i : ι) : Prop :=
  ∃ P : Subgroup (Sn n), IsPretransitive P (Letter n) ∧ Vertex K P (D.summand i)

variable [hp : Fact p.Prime] [CharP K p]

theorem transitive_once (hn : n = p^d) : ∃! i, TransitiveVertex D i := by
  have hpos : 1 ≤ n := hn.symm ▸ pow_pos hp.out.pos _
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
  obtain ⟨P,hs,ha,h⟩ := regular_row D hn
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp h
  refine ⟨i.val,⟨P,(transitive_iff_order hpos hs).mpr ha,i.property⟩,?_⟩
  rintro j ⟨Q,htr,hj⟩
  have hv := (D.vertex_iff Q j).mp hj
  have hq := vertex_p_group p (D.prim j).idem hv
  have hs' := necessary K hq hpos (D.summandRet j) (D.indecomp j) hj
  have ha' := (transitive_iff_order hpos hs').mp htr
  obtain ⟨g,hg⟩ := FreeAction.conjugate hs hs' (ha.trans ha'.symm)
  have hev := (D.vertex_iff P j).mpr (vertex_conjugate g hg (D.prim j) hv)
  exact congrArg Subtype.val (hi ⟨j,hev⟩)

theorem transitive_iff_power (p : ℕ) [Fact p.Prime] [CharP K p] (hn : 1 ≤ n) :
    (∃ i, TransitiveVertex D i) ↔ ∃ d : ℕ, n = p^d := by
  constructor
  · rintro ⟨i,P,htr,hv⟩
    let : FiniteDimensional K (lie K n) := lie_finite K n
    let : StablePowers (End K (lie K n)) := StablePowers.finite_dimension K _
    have hg := vertex_p_group p (D.prim i).idem ((D.vertex_iff _ i).mp hv)
    have hs := necessary K hg hn (D.summandRet i) (D.indecomp i) hv
    obtain ⟨a,ha⟩ := hg.exists_card_eq
    exact ⟨a,((transitive_iff_order hn hs).mp htr).symm.trans ha⟩
  · rintro ⟨d,hd⟩
    exact (transitive_once D hd).exists

end
end CommutingLifts.LieVertices.Small
