module
public import CommutingLifts.LieVerticesLieFlags

/-!
# The incidence numbers on the two sides of a cut flag, including endpoint cuts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags

variable {D : Type} [PartialOrder D] {l m r : D} {K : Type} [Field K]

namespace Cut

theorem concat_mono {x u : Chain l m} {y v : Chain m r}
    (h : (concat x y).val ⊆ (concat u v).val) : x.val ⊆ u.val ∧ y.val ⊆ v.val := by
  have e := filter_subset_filter (· ≤ m) h
  have f := filter_subset_filter (m ≤ ·) h
  change (lower (concat x y) (seam x y)).val ⊆ (lower (concat u v) (seam u v)).val at e
  change (upper (concat x y) (seam x y)).val ⊆ (upper (concat u v) (seam u v)).val at f
  rw [low_concat,low_concat] at e
  rw [high_concat,high_concat] at f
  exact ⟨e,f⟩

theorem separation {x u : Chain l m} {y v : Chain m r}
    (h : Adds (concat x y).val (concat u v).val) :
    (Adds x.val u.val ∧ y = v) ∨ (x = u ∧ Adds y.val v.val) := by
  obtain ⟨hx,hy⟩ := concat_mono h.sub
  obtain ⟨i,hi,he⟩ := h
  have he' : i ∈ (concat u v).val := he ▸ mem_insert_self ..
  change insert i (x.val ∪ y.val) = u.val ∪ v.val at he
  obtain ⟨hn,hk⟩ := not_or.mp (mt mem_union.mpr hi)
  have both (j) (hj : j ∈ u.val ∪ v.val) : j = i ∨ j ∈ x.val ∨ j ∈ y.val := by
    rw [← he] at hj
    simpa only [mem_insert,mem_union] using hj
  have low (j) (hj : j ∈ u.val) : j = i ∨ j ∈ x.val := by
    rcases both j (mem_union_left _ hj) with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · have eq := le_antisymm (u.property.within j hj).2 (y.property.within j h).1
      exact Or.inr (eq.symm ▸ x.property.last)
  have high (j) (hj : j ∈ v.val) : j = i ∨ j ∈ y.val := by
    rcases both j (mem_union_right _ hj) with h|h|h
    · exact Or.inl h
    · have eq := le_antisymm (x.property.within j h).2 (v.property.within j hj).1
      exact Or.inr (eq.symm ▸ y.property.first)
    · exact Or.inr h
  rcases mem_union.mp he' with h|h
  · have nv : i ∉ v.val := by
      intro e
      have eq := le_antisymm (u.property.within i h).2 (v.property.within i e).1
      exact hn (eq.symm ▸ x.property.last)
    left
    exact ⟨⟨i,hn,Subset.antisymm (insert_subset h hx) (fun j hj => mem_insert.mpr (low j hj))⟩,
      Subtype.ext (Subset.antisymm hy (fun j hj => (high j hj).resolve_left (fun t => nv (t ▸ hj))))⟩
  · have nu : i ∉ u.val := by
      intro e
      have eq := le_antisymm (u.property.within i e).2 (v.property.within i h).1
      exact hn (eq.symm ▸ x.property.last)
    right
    exact ⟨Subtype.ext (Subset.antisymm hx (fun j hj => (low j hj).resolve_left (fun t => nu (t ▸ hj)))),
      i,hk,Subset.antisymm (insert_subset h hy) (fun j hj => mem_insert.mpr (high j hj))⟩

theorem offset (x : Chain l m) (y : Chain m r) {i : D} (h : m < i) :
    position (concat x y).val i = (x.val.card-1) + position y.val i := by
  let t := y.val.filter (· < i)
  have he : (concat x y).val.filter (· < i) = x.val ∪ t := by
    rw [show (concat x y).val = x.val ∪ y.val from rfl,filter_union,
      filter_true_of_mem (fun j hj => ((x.property.within j hj).2.trans_lt h))]
  have hm : x.val ∩ t = {m} := by
    ext j
    rw [mem_inter,mem_singleton]
    exact ⟨fun e => le_antisymm (x.property.within j e.1).2
      (y.property.within j (mem_filter.mp e.2).1).1,
      by rintro rfl; exact ⟨x.property.last,mem_filter.mpr ⟨y.property.first,h⟩⟩⟩
  have ht := card_union_add_card_inter x.val t
  rw [hm,card_singleton] at ht
  have hn := card_pos.mpr (show x.val.Nonempty from ⟨m,x.property.last⟩)
  unfold position
  rw [he]
  change _ = _ + t.card
  omega

variable (K : Type) [Field K]

def parity (x : Chain l r) := (-1 : K) ^ (x.val.card-1)

theorem inc_low (x u : Chain l m) (y : Chain m r) :
    incidence K (concat u y).val (concat x y).val = incidence K u.val x.val := by
  by_cases h : Adds x.val u.val
  · obtain ⟨i,hn,he⟩ := h
    have ha : Inserted i x u := ⟨hn,he⟩
    have e := insert_low ha y
    rw [incidence_at K e.1 e.2,incidence_at K hn he]
    have ht : y.val.filter (· < i) = ∅ := by
      ext j
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun k => k.2.not_ge ((u.property.within _ ha.mem).2.trans (y.property.within _ k.1).1)
    unfold position
    rw [show (concat x y).val = x.val ∪ y.val from rfl,filter_union,ht,union_empty]
  · have ht : ¬Adds (concat x y).val (concat u y).val := by
      intro e
      rcases separation e with ⟨e,_⟩|⟨_,e⟩
      · exact h e
      · exact (Nat.succ_ne_self _ e.card.symm)
    simp [incidence,ht,h]

theorem inc_high (x : Chain l m) (y v : Chain m r) :
    incidence K (concat x v).val (concat x y).val = parity K x * incidence K v.val y.val := by
  by_cases h : Adds y.val v.val
  · obtain ⟨i,hn,he⟩ := h
    have ha : Inserted i y v := ⟨hn,he⟩
    have e := insert_high ha x
    have hi := (v.property.within _ ha.mem).1.lt_of_ne (fun h => hn (h ▸ y.property.first))
    rw [incidence_at K e.1 e.2,incidence_at K hn he,offset x y hi,pow_add]
    rfl
  · have ht : ¬Adds (concat x y).val (concat x v).val := by
      intro e
      rcases separation e with ⟨e,_⟩|⟨_,e⟩
      · exact (Nat.succ_ne_self _ e.card.symm)
      · exact h e
    simp [incidence,ht,h]

theorem inc_diag (x : Chain l r) : incidence K x.val x.val = 0 := by
  by_contra e
  exact Nat.succ_ne_self _ ((incidence_ne K).mp e).card.symm

theorem incidence_concat (x u : Chain l m) (y v : Chain m r) :
    incidence K (concat u v).val (concat x y).val =
      (if y = v then incidence K u.val x.val else 0) +
      (if x = u then parity K x * incidence K v.val y.val else 0) := by
  by_cases hy : y = v
  · subst v
    rw [inc_low,ite_eq_left rfl]
    split_ifs with e
    · subst u
      simp [inc_diag]
    · simp
  by_cases hx : x = u
  · subst u
    simp [inc_high,hy]
  rw [ite_eq_right hy,ite_eq_right hx,zero_add]
  by_contra h
  exact (separation ((incidence_ne K).mp h)).elim (fun h => hy h.2) (fun h => hx h.1)

end Cut
end Flags

end LieVertices

end
end CommutingLifts
