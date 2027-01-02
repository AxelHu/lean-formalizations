module
public import PrefixChoice.FifthLetter

/-!
# Selecting two high-frequency symbols at a time
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable {Y : Type} {S : Finset Y} {g : Y → α}

theorem count_light [Fintype α] (S : Finset Y) (g : Y → α) (m : ℕ) :
    #(S.filter fun y => countAt S g (g y) ≤ m) ≤ Fintype.card α * m := by
  let L := S.filter fun y => countAt S g (g y) ≤ m
  have hv (a : α) : #(L.filter fun y => g y = a) ≤ m := by
    by_cases h : countAt S g a ≤ m
    · exact le_trans (card_le_card (show _ ⊆ S.filter (fun y => g y = a) from
        fun _ hy => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,
          (mem_filter.mp hy).2⟩)) h
    · suffices (L.filter fun y => g y = a) = ∅ by simp [this]
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy',he⟩ := mem_filter.mp hy
      exact h (he ▸ (mem_filter.mp hy').2)
  have hb := card_le_mul_card_image_of_maps_to (s := L) (t := univ) (f := g)
    (fun _ _ => mem_univ _) m (fun a _ => hv a)
  rw [card_univ,mul_comm] at hb
  exact hb

theorem all_heavy [Fintype α] {m : ℕ} {B : Finset (Finset Y)}
    (hd : (↑B : Set (Finset Y)).PairwiseDisjoint id)
    (hs : ∀ b ∈ B, b ⊆ S)
    (hm : Fintype.card α * m < #B) :
    ∃ b ∈ B, ∀ e ∈ b.image g, m < countAt S g e := by
  by_contra! he
  let L := S.filter fun y => countAt S g (g y) ≤ m
  have ha (b) (hb : b ∈ B) : ∃ y, y ∈ L ∧ y ∈ b := by
    obtain ⟨_,hy,h⟩ := he b hb
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    exact ⟨y,mem_filter.mpr ⟨hs b hb hy',h⟩,hy'⟩
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hm)
  obtain ⟨y,_,_⟩ := ha b hb
  have : Nonempty Y := ⟨y⟩
  choose! f hf using ha
  have hi : #B ≤ #L := by
    refine card_le_card_of_injOn f (fun b hb => (hf b hb).1) ?_
    intro b hb c hc heq
    by_contra hne
    have hdis : Disjoint b c := hd hb hc hne
    exact disjoint_left.mp hdis (hf b hb).2 (heq.symm ▸ (hf c hc).2)
  exact hm.not_ge (hi.trans (count_light S g m))

/-- Earlier pairs are inserted into the reservoir. Each new pair must be
incompatible with the current letters and *every* old reservoir letter. -/
inductive Ladder (H : α → X → Prop) (a : Finset α) : Finset α → ℕ → Prop
  | zero (s : Finset α) : Ladder H a s 0
  | add {s b : Finset α} {d : ℕ} (two : #b = 2)
      (ban : ∀ e ∈ s, ¬Visible H (insert e (a ∪ b)))
      (more : Ladder H a (s ∪ b) d) : Ladder H a s (d+1)

theorem Ladder.fits [Fintype α] {a E : Finset α} (hl : Ladder H a E n)
    (hm : Mesh H 4) (ha : #a ≤ 2) (hn : E.Nonempty) : #(a ∪ E)+2*n ≤ Fintype.card α := by
  induction hl with
  | zero s => simpa using card_le_univ (a ∪ s)
  | @add s b d ht hb _ ih =>
    have hd : Disjoint (a ∪ s) b := by
      refine disjoint_left.mpr fun e he hbe => ?_
      rcases mem_union.mp he with he|he
      · obtain ⟨z,hz⟩ := hn
        exact disjoint_left.mp (five_distinct hm ha ht.le (hb z hz)).2.2.1 he hbe
      · exact (five_distinct hm ha ht.le (hb e he)).2.2.2 (mem_union_right _ hbe)
    have hu := ih (hn.mono subset_union_left)
    rw [← union_assoc,card_union_of_disjoint hd,ht] at hu
    omega

end PrefixChoice.Window
