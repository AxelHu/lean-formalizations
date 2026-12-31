module
public import CommutingLifts.LieVerticesSupportDown
public import CommutingLifts.LieVerticesSmallVertexPrime
public import CommutingLifts.LieVerticesSmallRegularVertex

/-!
# The support of each individual summand is the downward closure of its vertices.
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

include p in
theorem below (hi : IsIdempotentElem e) (hq : AtVertex Q e)
    (b : EndoPermutation K Q M) (le : P ≤ Q) : localize P e ≠ 0 := by
  obtain ⟨X,fX,v,hv⟩ := b
  have hs (g : Q) (c : K) (a : A) : g • (c • a) = c • (g • a) := by
    apply LinearMap.ext
    intro x
    exact map_smul (act K G M g.val) c (a (act K G M g.val⁻¹ x))
  intro hz
  have sm : Small P e.val := br_zero.mp (congrArg Subtype.val hz)
  exact hq.nonzero hi (Subtype.ext (br_zero.mpr
    (downward v hv hs (Small.vertex_p_group p hi hq) le (fun g => e.property g.val) sm)))

variable [StablePowers (End K M)]
omit [Fact p.Prime] [CharP K p] in
theorem above (hi : Primitive e) (h : localize P e ≠ 0) : ∃ Q, P ≤ Q ∧ AtVertex Q e := by
  obtain ⟨R,hr⟩ := Small.exists_vertex hi
  obtain ⟨q,hq⟩ : ∃ q : G ⧸ R, q ∈ fixedPoints P (G ⧸ R) := by
    by_contra! h'
    exact h (killed_transfer R h' hr.1)
  exact ⟨stabilizer G q,(Counting.fixed_iff q).mp hq,
    (Green.vertex_class hi hr).mpr (Counting.coset_conjugate q)⟩

theorem at_iff (perm : ∀ Q : Subgroup G, IsPGroup p Q → EndoPermutation K Q M)
    (hi : Primitive e) : localize P e ≠ 0 ↔ ∃ Q, P ≤ Q ∧ AtVertex Q e := by
  refine ⟨above hi,?_⟩
  rintro ⟨Q,le,hv⟩
  exact below p hi.idem hv (perm Q (Small.vertex_p_group p hi.idem hv)) le

variable {ι : Type} [Fintype ι] (d : Parts K G M ι)

theorem maximal (perm : ∀ Q : Subgroup G, IsPGroup p Q → EndoPermutation K Q M)
    (P : Subgroup G) :
    Nontrivial (Brauer P (End K M)) ↔ ∃ i Q, P ≤ Q ∧ Vertex K Q (d.summand i) := by
  constructor
  · intro ht
    obtain ⟨i,hi⟩ := Small.Bounds.visible_part d P
    obtain ⟨Q,le,hq⟩ := above (d.prim i) hi
    exact ⟨i,Q,le,(d.vertex_iff Q i).mpr hq⟩
  · rintro ⟨i,Q,le,hv⟩
    have hz := (at_iff p perm (d.prim i) (P := P)).mpr ⟨Q,le,(d.vertex_iff Q i).mp hv⟩
    exact ⟨(localize P (d.p i)).val,0,fun eq => hz (Subtype.ext eq)⟩

end Support

end LieVertices

end
end CommutingLifts
