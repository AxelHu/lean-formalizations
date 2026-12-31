module
public import CommutingLifts.LieVerticesTopClasses

/-!
# Point flags are free and each possible filling of a deleted point belongs to the same orbit
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags.Ranked
open scoped Symmetry
variable {D G : Type} [Lattice D] [BoundedOrder D] [Group G] [Symmetry G D]
  {r : D → ℕ} {x y z : Full D} {i j : D}

/-- A regular action on points. The transporter between any two
points of a flat preserves the flat. -/
structure PointAction (G : Type) [Group G] [Symmetry G D] (r : D → ℕ) : Prop where
  strict : StrictMono r
  zero : r ⊥ = 0
  high : 1 < r ⊤
  moves : ∀ i, r i = 1 → ∀ g : G, r (Symmetry.relabel g i) = 1
  free : ∀ i, r i = 1 → Function.Injective (fun g : G => Symmetry.relabel g i)
  trans : ∀ i j, r i = 1 → r j = 1 → ∃ g : G, Symmetry.relabel g i = j
  keeps : ∀ i j, r i = 1 → i ≤ j → ∀ g : G, Symmetry.relabel g i ≤ j →
    Symmetry.relabel g j = j

namespace PointAction
open Symmetry

variable (t : PointAction G r)

theorem image_mem {i : D} (h : i ∈ x.val) (g : G) :
    relabel g i ∈ (g • x).val := by
  rw [data]
  exact mem_map.mpr ⟨_,h,rfl⟩

include t

theorem erase (hx : x.val.card = r ⊤ + 1) :
    ∃ (i : D) (y : Full D), r i = 1 ∧ Inserted i y x := by
  obtain ⟨i,hi,ri⟩ := hit t.strict hx 1 t.high.le
  have ho : ⊥ ≠ i := by intro h; rw [← h,t.zero] at ri; omega
  have ht : ⊤ ≠ i := by intro h; rw [← h] at ri; exact t.high.ne ri.symm
  have ok : Valid ⊥ ⊤ (x.val.erase i) :=
    ⟨mem_erase.mpr ⟨ho,x.property.first⟩,mem_erase.mpr ⟨ht,x.property.last⟩,
      fun _ _ => ⟨bot_le,le_top⟩,fun a ha b hb =>
        x.property.total a (mem_erase.mp ha).2 b (mem_erase.mp hb).2⟩
  exact ⟨i,⟨_,ok⟩,ri,notMem_erase _ _,insert_erase hi⟩

theorem distinct (hx : x.val.card = r ⊤ + 1) :
    Function.Injective (fun g : G => g • x) := by
  intro g h hg
  obtain ⟨i,y,ri,hy⟩ := t.erase hx
  have ha := image_mem hy.mem g
  change g • x = h • x at hg
  rw [hg] at ha
  exact t.free i ri (level_eq t.strict (x := h • x) ha (image_mem hy.mem h)
    ((t.moves i ri g).trans (t.moves i ri h).symm))

theorem missing (a : Inserted i y x) (ri : r i = 1) (rj : r j = 1) :
    j ∉ y.val := by
  intro hj
  exact a.1 (level_eq t.strict (x := x) a.mem (a.sub hj) (ri.trans rj.symm) ▸ hj)

theorem above (a : Inserted i y x) (ri : r i = 1) {k : D} (hk : k ∈ y.val)
    (ne : k ≠ ⊥) : i ≤ k := by
  refine (x.property.total _ a.mem _ (a.sub hk)).resolve_right ?_
  intro h
  have lo := t.strict (bot_lt_iff_ne_bot.mpr ne)
  have hi := t.strict (h.lt_of_ne (fun e => a.1 (e ▸ hk)))
  have := t.zero
  omega

theorem fills (a : Inserted i y x) (ri : r i = 1) (b : Inserted j y z) (rj : r j = 1) :
    ∃ g : G, g • x = z := by
  obtain ⟨g,hg⟩ := t.trans i j ri rj
  have comm (k : D) (hk : k ∈ y.val) : relabel g k = k := by
    by_cases ne : k = ⊥
    · rw [ne,OrderIso.map_bot]
    apply t.keeps i k ri (t.above a ri hk ne)
    exact hg.symm ▸ t.above b rj hk ne
  refine ⟨g,Subtype.ext ?_⟩
  rw [data,← a.2,← b.2,map_insert]
  have h : y.val.map (relabel g).toOrderEmbedding.toEmbedding = y.val := by
    ext k
    rw [mem_map]
    change (∃ l ∈ y.val, relabel g l = k) ↔ _
    constructor
    · rintro ⟨l,hl,rfl⟩
      rwa [comm l hl]
    · exact fun h => ⟨k,h,comm k h⟩
  rw [h]
  exact congrArg (fun d => insert d y.val) hg

end PointAction
end Flags.Ranked

end LieVertices

end
end CommutingLifts
