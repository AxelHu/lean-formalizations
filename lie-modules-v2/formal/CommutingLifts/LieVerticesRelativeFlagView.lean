module
public import CommutingLifts.LieVerticesRelativeGaps
public import CommutingLifts.LieVerticesFlagOrbits

/-!
# Encoding chamber words as actual bounded flags
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable {D : Type} [Lattice D] [BoundedOrder D] [Nontrivial D]

open Flags


/-- Only the image of vertices is used. In the application tag is restriction
to the affine chart. The order is reversed because our words start at the
largest proper flat. -/
structure FlagView (E Y : P) (D : Type) [Lattice D] [BoundedOrder D] where
  tag : P → D
  proper : ∀ ⦃x⦄, Vertex E Y x → ⊥ < tag x ∧ tag x < ⊤
  faithful : ∀ ⦃x y⦄, Vertex E Y x → Vertex E Y y → tag x = tag y → x = y
  flip : ∀ ⦃x y⦄, Vertex E Y x → Vertex E Y y → x < y → tag y < tag x

namespace FlagView

variable (d : FlagView E Y D)

omit [Nontrivial D] in
theorem tagged (ha : Chamber E Y a) : (a.map d.tag).Pairwise (· > ·) :=
  List.pairwise_map.mpr (ha.walk.strict.imp_of_mem fun hx hy he =>
    d.flip (ha.vertex hx) (ha.vertex hy) he)

omit [Nontrivial D] in
theorem internal (ha : Chamber E Y a) {z : D} (hz : z ∈ a.map d.tag) :
    ⊥ < z ∧ z < ⊤ := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact d.proper (ha.vertex hx)

omit [Nontrivial D] [BoundedOrder D] in
theorem total_word {l : List D} (h : l.Pairwise (· > ·)) {i j : D}
    (hi : i ∈ l) (hj : j ∈ l) : i ≤ j ∨ j ≤ i := by
  induction l with
  | nil => simp at hi
  | cons x l ih =>
    rcases List.mem_cons.mp hi with rfl|hi <;> rcases List.mem_cons.mp hj with he|hj
    · exact Or.inl he.ge
    · exact Or.inr (List.rel_of_pairwise_cons h hj).le
    · exact Or.inl (he.symm ▸ (List.rel_of_pairwise_cons h hi).le)
    · exact ih (List.pairwise_cons.mp h).2 hi hj

def pack (a : List P) := insert (⊥ : D) (insert ⊤ (a.map d.tag).toFinset)

omit [Nontrivial D] [Geometry P] in
theorem packaged {i : D} : i ∈ d.pack a ↔ i = ⊥ ∨ i = ⊤ ∨ ∃ x ∈ a, d.tag x = i := by
  simp [pack]

omit [Nontrivial D] in
theorem valid (ha : Chamber E Y a) : Valid ⊥ ⊤ (d.pack a) := by
  refine ⟨by simp [pack],by simp [pack],fun _ _ => ⟨bot_le,le_top⟩,?_⟩
  intro i hi j hj
  simp only [pack,mem_insert,List.mem_toFinset] at hi hj
  rcases hi with rfl | rfl | hi
  · exact Or.inl bot_le
  · exact Or.inr le_top
  rcases hj with rfl | rfl | hj
  · exact Or.inr bot_le
  · exact Or.inl le_top
  exact total_word (d.tagged ha) hi hj

theorem pack_card (ha : Chamber E Y a) : (d.pack a).card = a.length + 2 := by
  have hb : (⊥ : D) ∉ (a.map d.tag).toFinset :=
    fun h => (lt_irrefl _) (d.internal ha (List.mem_toFinset.mp h)).1
  have ht : (⊤ : D) ∉ (a.map d.tag).toFinset :=
    fun h => (lt_irrefl _) (d.internal ha (List.mem_toFinset.mp h)).2
  rw [pack,card_insert_of_notMem (by simp [hb]),card_insert_of_notMem ht,
    List.toFinset_card_of_nodup (d.tagged ha).nodup,List.length_map]

omit [Nontrivial D] in
theorem mem_tag (ha : Chamber E Y a) (hx : Vertex E Y x) :
    d.tag x ∈ d.pack a ↔ x ∈ a := by
  rw [d.packaged]
  constructor
  · rintro (he | he | ⟨y,hy,he⟩)
    · exact ((d.proper hx).1.ne he.symm).elim
    · exact ((d.proper hx).2.ne he).elim
    · rwa [← d.faithful (ha.vertex hy) hx he]
  · exact fun h => Or.inr (Or.inr ⟨x,h,rfl⟩)

omit [Nontrivial D] in
theorem pack_injective (ha : Chamber E Y a) (hb : Chamber E Y b)
    (he : d.pack a = d.pack b) : a = b := by
  apply ha.walk.strict.eq_of_mem_iff hb.walk.strict
  intro z
  constructor
  · intro hz
    rw [← d.mem_tag hb (ha.vertex hz),← he,d.mem_tag ha (ha.vertex hz)]
    exact hz
  · intro hz
    rw [← d.mem_tag ha (hb.vertex hz),he,d.mem_tag hb (hb.vertex hz)]
    exact hz

end FlagView

end
end CommutingLifts.LieVertices.Relative
