module

public import CommutingLifts.LieVerticesAffineRegularView
public import CommutingLifts.LieVerticesRelativeFlagClass

/-!
# Packing ordinary chambers as bounded flags
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module OrderDual
namespace View

variable {P D : Type} [Lattice P] [BoundedOrder P] [Geometry P]
    [Lattice D] [BoundedOrder D] (d : P ≃o Dᵒᵈ)
    {a b c t : List P} {x y : P}

abbrev Complete (a : List P) := Chamber ⊤ (⊥ : P) a

/-- The last letter already represents the lower endpoint of the bounded
flag. Restore only the upper endpoint. -/
def pack (a : List P) := insert (⊤ : D) (a.map (tag d)).toFinset

omit [Geometry P] [BoundedOrder P] in
theorem mem_pack {i : D} : i ∈ pack d a ↔ i = ⊤ ∨ ∃ x ∈ a, tag d x = i := by
  simp [pack]

theorem proper (ha : Complete a) (hx : x ∈ a) : tag d x ≠ ⊤ := by
  intro h
  exact (ha.vertex hx).1.ne ((tag_inj d) ((tag_bot d).trans h.symm))

omit [BoundedOrder D] in
theorem tagged (ha : Complete a) :
    (a.map (tag d)).Pairwise (· > ·) :=
  List.pairwise_map.mpr (ha.walk.strict.imp fun hx => (tag_lt d).mpr hx)

theorem valid (ha : Complete a) : Flags.Valid ⊥ ⊤ (pack d a) := by
  refine ⟨?_,by simp [pack],fun _ _ => ⟨bot_le,le_top⟩,?_⟩
  · have he := ha.fills bot_le
    rw [sup_bot_eq] at he
    cases a using List.reverseRecOn with
    | nil =>
      have h : (⊥ : P) = ⊤ := he
      exact (mem_pack d).mpr (Or.inl
        ((tag_top d).symm.trans ((congrArg (tag d) h.symm).trans (tag_bot d))))
    | append_singleton a x =>
      rw [finish_snoc] at he
      exact (mem_pack d).mpr (Or.inr ⟨x,by simp,by rw [he,tag_top]⟩)
  · intro i hi j hj
    rw [pack,mem_insert,List.mem_toFinset] at hi hj
    rcases hi with rfl|hi
    · exact Or.inr le_top
    rcases hj with rfl|hj
    · exact Or.inl le_top
    exact FlagView.total_word (tagged d ha) hi hj

theorem pack_length (ha : Complete a) :
    (pack d a).card = height d ⊤ + 1 := by
  have ht : (⊤ : D) ∉ (a.map (tag d)).toFinset := by
    intro he
    obtain ⟨x,hx,h⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact proper d ha hx h
  have he := ha.length
  rw [Geometry.zero,zero_add] at he
  rw [pack,card_insert_of_notMem ht,List.toFinset_card_of_nodup (tagged d ha).nodup,
    List.length_map,he,whole]

theorem mem_word (ha : Complete a) (hx : x ∈ a)
    (h : tag d x ∈ pack d b) : x ∈ b := by
  rcases (mem_pack d).mp h with he|⟨y,hy,he⟩
  · exact (proper d ha hx he).elim
  · rwa [← tag_inj d he]

theorem pack_inj (ha : Complete a) (hb : Complete b)
    (he : pack d a = pack d b) : a = b := by
  apply ha.walk.strict.eq_of_mem_iff hb.walk.strict
  intro x
  exact ⟨fun hx => mem_word d ha hx (he ▸ (mem_pack d).mpr (.inr ⟨x,hx,rfl⟩)),
    fun hx => mem_word d hb hx (he.symm ▸ (mem_pack d).mpr (.inr ⟨x,hx,rfl⟩))⟩

omit [Geometry P] [BoundedOrder P] in
theorem add (a b : List P) (x : P) :
    insert (tag d x) (pack d (a++b)) = pack d (a++x::b) := by
  ext i
  simp only [pack,List.map_append,List.map_cons,mem_insert,List.mem_toFinset,
    List.mem_append,List.mem_cons]
  tauto

theorem missing (ha : Complete (a ++ x :: b)) :
    tag d x ∉ pack d (a++b) := by
  intro h
  have hx : x ∈ a ++ x :: b := by simp
  have hn := mem_word d ha hx h
  have hd := ha.walk.strict
  rcases List.mem_append.mp hn with hl|hr
  · exact (lt_irrefl x) ((List.pairwise_append.mp hd).2.2 x hl x (by simp))
  · exact (lt_irrefl x) (List.rel_of_pairwise_cons (List.pairwise_append.mp hd).2.1 hr)

theorem position (ha : Complete (a ++ x :: b)) :
    Flags.position (pack d (a++b)) (tag d x) = b.length := by
  have hd := ha.walk.strict
  have hb := (List.pairwise_append.mp hd).2.1
  have he : (pack d (a++b)).filter (· < tag d x) = (b.map (tag d)).toFinset := by
    ext i
    rw [mem_filter,mem_pack,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨rfl|⟨z,hz,rfl⟩,hi⟩
      · exact (not_lt_of_ge le_top hi).elim
      rcases List.mem_append.mp hz with h|h
      · exact (lt_asymm ((tag_lt d).mp hi)
          ((List.pairwise_append.mp hd).2.2 z h x (by simp))).elim
      · exact ⟨z,h,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨.inr ⟨z,List.mem_append_right _ hz,rfl⟩,
        (tag_lt d).mpr (List.rel_of_pairwise_cons hb hz)⟩
  have hm := tagged d ha
  rw [List.map_append,List.map_cons] at hm
  have hn := (List.pairwise_cons.mp (List.pairwise_append.mp hm).2.1).2.nodup
  rw [Flags.position,he,List.toFinset_card_of_nodup hn,List.length_map]

theorem sign (K : Type) [Field K] (ha : Complete (a ++ x :: b)) :
    Flags.incidence K (pack d (a++x::b)) (pack d (a++b)) = (-1 : K)^b.length := by
  rw [Flags.incidence_at K (missing d ha) (add d a b x),position d ha]

end View

end
end CommutingLifts.LieVertices.AffineRegular
