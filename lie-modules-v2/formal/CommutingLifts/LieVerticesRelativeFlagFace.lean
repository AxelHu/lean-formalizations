module
public import CommutingLifts.LieVerticesRelativeFlagView

/-!
# The actual insertion incidence and its constant sign
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable {D : Type} [Lattice D] [BoundedOrder D]

open Flags

namespace FlagView

variable (d : FlagView E Y D)

omit [Geometry P] in
theorem add_tag (a b : List P) (x : P) :
    insert (d.tag x) (d.pack (a++b)) = d.pack (a++x::b) := by
  ext i
  simp only [pack,List.map_append,List.map_cons,mem_insert,List.mem_toFinset,List.mem_append,
    List.mem_cons]
  tauto

theorem below (hc : Chamber E Y (a ++ x :: b)) (z : P) (hz : z ∈ b) :
    d.tag z < d.tag x := by
  have hx := hc.vertex (x := x) (by simp)
  have hz' := hc.vertex (x := z) (by simp [hz])
  exact d.flip hx hz' (List.rel_of_pairwise_cons (List.pairwise_append.mp hc.walk.strict).2.1 hz)

theorem above (hc : Chamber E Y (a ++ x :: b)) (z : P) (hz : z ∈ a) :
    d.tag x < d.tag z := by
  have hx := hc.vertex (x := x) (by simp)
  have hz' := hc.vertex (x := z) (by simp [hz])
  exact d.flip hz' hx ((List.pairwise_append.mp hc.walk.strict).2.2 z hz x (by simp))

theorem missing (hc : Chamber E Y (a ++ x :: b)) : d.tag x ∉ d.pack (a++b) := by
  have hx := d.proper (hc.vertex (x := x) (by simp))
  rw [d.packaged]
  rintro (he | he | ⟨z,hz,he⟩)
  · exact hx.1.ne he.symm
  · exact hx.2.ne he
  rcases List.mem_append.mp hz with h | h
  · exact (d.above hc _ h).ne he.symm
  · exact (d.below hc _ h).ne he

theorem tag_position (hc : Chamber E Y (a ++ x :: b)) :
    position (d.pack (a++b)) (d.tag x) = b.length + 1 := by
  have hx := d.proper (hc.vertex (x := x) (by simp))
  have he : (d.pack (a++b)).filter (· < d.tag x) =
      insert ⊥ (b.map d.tag).toFinset := by
    ext i
    rw [mem_filter,d.packaged,mem_insert,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨rfl|rfl|⟨z,hz,rfl⟩,hi⟩
      · exact Or.inl rfl
      · exact (not_lt_of_ge le_top hi).elim
      rcases List.mem_append.mp hz with h|h
      · exact (lt_asymm hi (d.above hc z h)).elim
      · exact Or.inr ⟨z,h,rfl⟩
    · rintro (rfl | ⟨z,hz,rfl⟩)
      · exact ⟨Or.inl rfl,hx.1⟩
      · exact ⟨Or.inr (Or.inr ⟨z,List.mem_append_right _ hz,rfl⟩),d.below hc z hz⟩
  have hn : (⊥ : D) ∉ (b.map d.tag).toFinset := by
    intro h
    obtain ⟨z,hz,he'⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact (d.proper (hc.vertex (x := z) (by simp [hz]))).1.ne he'.symm
  have hd := d.tagged hc
  rw [List.map_append,List.map_cons] at hd
  have hb := (List.pairwise_cons.mp (List.pairwise_append.mp hd).2.1).2
  rw [position,he,card_insert_of_notMem hn,List.toFinset_card_of_nodup hb.nodup,List.length_map]

theorem incidence (K : Type) [Field K] (hc : Chamber E Y (a ++ x :: b)) :
    Flags.incidence K (d.pack (a ++ x :: b)) (d.pack (a++b)) = (-1 : K) ^ (b.length+1) := by
  rw [incidence_at K (d.missing hc) (d.add_tag a b x),d.tag_position hc]

end FlagView

end
end CommutingLifts.LieVertices.Relative
