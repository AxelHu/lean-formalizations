module
public import PrefixChoice.ResetGroups

/-!
# A large increase supplies disjoint pairs with a common initial word
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable {Y Z : Type}

theorem pack_pairs [DecidableEq Z] (S : Finset Y) (f : Y → Z) :
    ∃ B : Finset (Finset Y), (↑B : Set (Finset Y)).PairwiseDisjoint id ∧
      (∀ b ∈ B, b ⊆ S ∧ #b = 2 ∧ #(b.image f) ≤ 1) ∧
      #S ≤ #(S.image f) + 2*#B := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hp : #S ≤ #(S.image f)
    · exact ⟨∅,by simp,by simp,by simpa using hp⟩
    obtain ⟨u,hu,v,hv,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (lt_of_not_ge hp) (f := f) (fun _ hx => mem_image_of_mem f hx)
    let b : Finset Y := {u,v}
    have hb : b ⊆ S := by
      intro x hx
      simp only [b,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hu
      · exact hv
    have hn : b.Nonempty := ⟨u,mem_insert_self _ _⟩
    obtain ⟨B,hB,hc,hk⟩ := ih (S \ b) (sdiff_ssubset hb hn)
    have hd (c) (h : c ∈ B) : Disjoint b c :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp ((hc c h).1 hy)).2 hx
    have hj : b ∉ B := fun hx => disjoint_left.mp (hd _ hx) hn.choose_spec hn.choose_spec
    have h2 : #b = 2 := card_pair hne
    refine ⟨insert b B,?_,?_,?_⟩
    · rw [coe_insert]
      exact hB.insert fun c hc _ => hd c hc
    · intro c ht
      rcases mem_insert.mp ht with rfl|h
      · exact ⟨hb,h2,by simp [b,he]⟩
      · exact ⟨(hc _ h).1.trans sdiff_subset,(hc _ h).2⟩
    · have hi : #((S \ b).image f) ≤ #(S.image f) :=
        card_le_card (image_mono _ sdiff_subset)
      rw [card_insert_of_notMem hj]
      rw [card_sdiff_of_subset hb,h2] at hk
      omega

def headPart (f : ℕ → Y → α) (s : ℕ) (y : Y) := fun i : Fin s => f i.val y

theorem pair_from_head {f : ℕ → Y → α} {s : ℕ} {S b : Finset Y} (hs : b ⊆ S)
    (ht : #b = 2) (hp : #(b.image (headPart f s)) ≤ 1) : PairAt S f s b := by
  refine ⟨hs,ht,fun i hi => card_le_one.mpr ?_⟩
  intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  exact congrFun (card_le_one.mp hp _ (mem_image_of_mem _ hv) _
    (mem_image_of_mem _ hw)) (⟨i,hi⟩ : Fin s)

theorem current_pair {f : ℕ → Y → α} {S : Finset Y}
    (h : #(S.image (headPart f n)) < #S) : ∃ A, PairAt S f n A := by
  obtain ⟨B,_,hb,hc⟩ := pack_pairs S (headPart f n)
  obtain ⟨b,hb'⟩ := card_pos.mp (show 0 < #B by omega)
  obtain ⟨hs,h2,he⟩ := hb b hb'
  exact ⟨b,pair_from_head hs h2 he⟩

theorem rich_of_growth [Fintype α] {f : ℕ → Y → α} {S A : Finset Y} {u v s : ℕ}
    (ha : PairAt S f n A) (hp : Fintype.card α ^ (n-s) + 4 ≤ u)
    (h : #(S.image (headPart f s)) + 2*(Fintype.card α * v + 1) < #S) :
    Rich S f n A u v := by
  obtain ⟨B,hd,hb,hc⟩ := pack_pairs (S \ A) (headPart f s)
  have hi : #((S \ A).image (headPart f s)) ≤ #(S.image (headPart f s)) :=
    card_le_card (image_mono _ sdiff_subset)
  rw [card_sdiff_of_subset ha.sub,ha.two] at hc
  refine ⟨B,hd,?_,by omega⟩
  intro b hx
  obtain ⟨hs,h2,he⟩ := hb b hx
  have hd' : Disjoint A b :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hs hy)).2 hx
  exact ⟨hd',s,pair_from_head (hs.trans sdiff_subset) h2 he,hp⟩

theorem head_nodes (T : Finset (ℕ → α)) (hs : j ≤ n+1) :
    (nodes T (n+1)).image (headPart (col n) j) = nodes T j := by
  rw [nodes,nodes,image_image]
  refine image_congr fun w _ => ?_
  funext i
  simp only [Function.comp_apply,headPart,col,seg]
  rw [min_eq_left (show i.val ≤ n by omega)]

end PrefixChoice.Window
