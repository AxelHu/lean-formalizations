module
public import CommutingLifts.LieVerticesMissingRank

/-!
# A pair joining across the gap is present at exactly one intermediate partition
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags.Partition

variable {X K : Type}
namespace Path

open Matrix

variable [LinearOrder X] [Fintype X] [Nonempty X]

variable {x : Full (Setoid X)} {s t u v : Setoid X}

namespace Hole

variable (g : Hole x u v)

include g

omit [Fintype X] [LinearOrder X] [Nonempty X] in
theorem inside (h : u < s) (k : s < v) : Room x s := by
  have apart : s ∉ x.val := fun hs =>
    (g.disjoint s hs).elim h.not_ge k.not_ge
  have ht (i) (hi : i ∈ x.val) : i ≤ s ∨ s ≤ i :=
    (g.disjoint i hi).imp (fun e => e.trans h.le) (fun e => k.le.trans e)
  refine ⟨apart,mem_insert_of_mem x.property.first,mem_insert_of_mem x.property.last,
    fun _ _ => ⟨bot_le,le_top⟩,?_⟩
  intro i hi j hj
  rcases mem_insert.mp hi with rfl|hi₀ <;> rcases mem_insert.mp hj with rfl|hj₀
  · exact Or.inl le_rfl
  · exact (ht j hj₀).symm
  · exact ht i hi₀
  · exact x.property.total i hi₀ j hj₀

variable (hn : Near x)
include hn

theorem between (hs : Room x s) : u < s ∧ s < v := by
  obtain ⟨j,hj,ht⟩ := g.middle
  have he := same hn hs (g.inside hj ht)
  exact ⟨(split hs g.below).resolve_right
    (fun h => (line_strict (lt_trans h hj)).ne he),
    (split hs g.above).resolve_left
    (fun h => (line_strict (lt_trans ht h)).ne he.symm)⟩

theorem single {a b : X} (ha : ¬u a b) (hb : v a b) :
    ∃! r : {t // Room x t}, r.val a b := by
  have hl := (le_bind u a b).lt_of_not_ge (fun h => ha (h (bound_pair u a b)))
  obtain ⟨i,h,k⟩ := g.middle
  have ht : bind u a b < v := by
    apply (contains_pair u a b (h.le.trans k.le) hb).lt_of_ne
    intro he
    exact k.ne ((atom_pair u a b h (k.le.trans he.ge)).trans he)
  have hroom := g.inside hl ht
  refine ⟨⟨_,hroom⟩,bound_pair u a b,?_⟩
  intro r hr
  have he := contains_pair u a b (g.between hn r.property).1.le hr
  exact Subtype.ext (le_antisymm (by
    by_contra hk
    exact (line_strict (lt_of_le_not_ge he hk)).ne (same hn hroom r.property)) he)

end Hole

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
