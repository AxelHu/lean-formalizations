module
public import CommutingLifts.LieVerticesRetarget
public import Mathlib.Order.Sublattice

/-!
# Fixed flags are exactly the flags in the fixed lattice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction

namespace Flags

variable {D G : Type} [Group G] [Lattice D] [BoundedOrder D]

abbrev Full (D : Type) [PartialOrder D] [BoundedOrder D] := Chain (⊥ : D) ⊤

/-- Only the order action on the underlying lattice enters the construction. -/
class Symmetry (G D : Type) [Group G] [Lattice D] where
  relabel : G → D ≃o D
  identity : ∀ i, relabel 1 i = i
  product : ∀ g h i, relabel (g*h) i = relabel g (relabel h i)

namespace Symmetry

variable [Symmetry G D]

scoped instance flags : MulAction G (Full D) where
  smul g := Send.send (relabel g).toOrderEmbedding (relabel g).map_bot (relabel g).map_top
  one_smul x := by
    apply Subtype.ext
    ext i
    change i ∈ x.val.map (relabel (D := D) (1 : G)).toOrderEmbedding.toEmbedding ↔ _
    rw [mem_map]
    change (∃ a ∈ x.val, relabel (1 : G) a = i) ↔ _
    simp [identity]
  mul_smul g h x := by
    apply Subtype.ext
    change x.val.map (relabel (D := D) (g*h)).toOrderEmbedding.toEmbedding =
      (x.val.map (relabel (D := D) h).toOrderEmbedding.toEmbedding).map
        (relabel (D := D) g).toOrderEmbedding.toEmbedding
    rw [map_map]
    congr 1
    exact Function.Embedding.ext fun i => product g h i

theorem data (g : G) (x : Full D) :
    (g • x : Full D).val = x.val.map (relabel (D := D) g).toOrderEmbedding.toEmbedding := rfl

theorem grades (g : G) (x : Full D) : rank (g • x) = rank x :=
  Send.preserves_rank (relabel g).toOrderEmbedding (relabel g).map_bot (relabel g).map_top x

theorem matrix (K : Type) [Field K] (g : G) (x y : Full D) :
    coboundary K ⊥ ⊤ (g • x) (g • y) = coboundary K ⊥ ⊤ x y :=
  Send.differential (relabel g).toOrderEmbedding (relabel g).map_bot (relabel g).map_top K x y

theorem strict_index {x : Full D} {i j : D} (hi : i ∈ x.val) (h : i < j) :
    position x.val i < position x.val j := by
  apply card_lt_card
  constructor
  · intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.trans h⟩
  · intro hx
    exact (lt_irrefl i) (mem_filter.mp (hx (mem_filter.mpr ⟨hi,h⟩))).2

theorem index_unique {x : Full D} {i j : D} (hi : i ∈ x.val) (hj : j ∈ x.val)
    (he : position x.val i = position x.val j) : i = j := by
  by_contra hn
  rcases comparable x hi hj hn with h|h
  · exact (strict_index (x := x) hi h).ne he
  · exact (strict_index (x := x) hj h).ne he.symm

theorem fixes_flag (g : G) (x : Full D) :
    g • x = x ↔ ∀ i ∈ x.val, relabel g i = i := by
  constructor
  · intro h i hi
    have he := congrArg Subtype.val h
    rw [data] at he
    have hm := mem_map_of_mem (relabel (D := D) g).toOrderEmbedding.toEmbedding hi
    have hp := Send.positions (relabel g).toOrderEmbedding x.val i
    rw [he] at hm hp
    exact index_unique (x := x) hm hi hp
  · intro hf
    apply Subtype.ext
    rw [data]
    ext i
    rw [mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      change relabel g j ∈ _
      rwa [hf _ hj]
    · exact fun h => ⟨i,h,hf _ h⟩

end Symmetry
end Flags

end LieVertices

end
end CommutingLifts
