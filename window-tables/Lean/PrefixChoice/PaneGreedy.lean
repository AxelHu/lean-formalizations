module
public import PrefixChoice.PaneEdge

/-!
# Ordered extraction with a local bound on the number of deletions
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {S : Finset ℕ} {L k : ℕ} {bad : ℕ → ℕ} {G : ℕ → ℕ → Prop}

def Deck (L h : ℕ) (G : ℕ → ℕ → Prop) (bad : ℕ → ℕ) : Prop :=
  ∀ i, L < i → i ≤ h → ∀ V : Finset ℕ, (∀ a ∈ V, i < a ∧ a ≤ h ∧ ¬G i a) →
    #V ≤ bad i

def Chain (G : ℕ → ℕ → Prop) (S : Finset ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → G i j

def tax (bad : ℕ → ℕ) (i : ℕ) := 1+bad i

theorem first_small (hn : S.Nonempty) (hu : ∀ x ∈ S, x ≤ h) :
    S.min' hn + #S ≤ h+1 := by
  let a := S.min' hn
  have ha := hu _ (S.min'_mem hn)
  have hm : #S ≤ #(range (h+1-a)) := by
    apply card_le_card_of_injOn fun x => x-a
    · intro x hx
      have := hu x hx
      have : a ≤ x := min'_le _ _ hx
      exact mem_range.mpr (show x-a < h+1-a by omega)
    intro x hx y hy he
    have : a ≤ x := min'_le _ _ hx
    have : a ≤ y := min'_le _ _ hy
    change x-a = y-a at he
    omega
  rw [card_range] at hm
  change a + #S ≤ h+1
  change a ≤ h at ha
  omega

theorem Deck.choose (hd : Deck L h G bad) (hm : Monotone bad) (k i : ℕ)
    (hs : ∀ x ∈ S, L < x ∧ x ≤ h)
    (hr : walk (L+1) (tax bad) (i+k) ≤ h)
    (hc : h+1 ≤ walk (L+1) (tax bad) i + #S) :
    ∃ Z ⊆ S, #Z = k+1 ∧ Chain G Z := by
  let v := walk (L+1) (tax bad)
  have hinc : Monotone v := by
    apply monotone_nat_of_le_succ
    intro j
    unfold v
    rw [walk]
    exact Nat.le_add_right _ _
  induction k generalizing i S with
  | zero =>
    have h1 : h+1 ≤ h + #S := hc.trans (Nat.add_le_add_right hr _)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #S by omega)
    refine ⟨{x},singleton_subset_iff.mpr hx,card_singleton _,?_⟩
    intro a ha b hb
    rw [mem_singleton.mp ha,mem_singleton.mp hb]
    intro hh
    exact absurd hh (lt_irrefl _)
  | succ k ih =>
    have hih : v i ≤ h := (hinc (Nat.le_add_right _ _)).trans hr
    change h+1 ≤ v i + #S at hc
    have hn : S.Nonempty := card_pos.mp (by omega)
    let x := S.min' hn
    have hx : x ∈ S := S.min'_mem hn
    have hx' : x + #S ≤ h+1 := first_small hn (fun a ha => (hs a ha).2)
    have hp : x ≤ v i := by omega
    let U := S.erase x
    let V := U.filter fun a => ¬G x a
    let W := U.filter fun a => ¬¬G x a
    have hu (a : ℕ) (ha : a ∈ U) : x < a ∧ a ∈ S := by
      obtain ⟨hne,ht⟩ := mem_erase.mp ha
      exact ⟨lt_of_le_of_ne (min'_le S a ht) hne.symm,ht⟩
    have hv : #V ≤ bad (v i) := by
      apply le_trans _ (hm hp)
      apply hd x (hs x hx).1 (hs x hx).2
      intro a ha
      obtain ⟨ht,he⟩ := mem_filter.mp ha
      exact ⟨(hu a ht).1,(hs _ (hu a ht).2).2,he⟩
    have hw (a : ℕ) (ha : a ∈ W) : x < a ∧ a ∈ S ∧ G x a := by
      obtain ⟨ht,he⟩ := mem_filter.mp ha
      exact ⟨(hu a ht).1,(hu a ht).2,not_not.mp he⟩
    have hc' : h+1 ≤ v (i+1) + #W := by
      have he : #V+#W = #U := card_filter_add_card_filter_not (fun a => ¬G x a)
      have hu' : #U = #S-1 := card_erase_of_mem hx
      have hstep : v (i+1) = v i + (1+bad (v i)) := rfl
      omega
    obtain ⟨Z,hZ,hk,hch⟩ := ih (S := W) (i+1) (fun a ha => hs a (hw a ha).2.1)
      (by rwa [show i+1+k = i+k.succ by omega]) hc'
    have hz (a) (ha : a ∈ Z) := hw a (hZ ha)
    have hne : x ∉ Z := fun ha => lt_irrefl _ (hz x ha).1
    refine ⟨insert x Z,insert_subset hx (fun {a} ha => (hz a ha).2.1),
      by rw [card_insert_of_notMem hne,hk],?_⟩
    intro a ha b hb hl
    rcases mem_insert.mp hb with rfl|hb'
    · rcases mem_insert.mp ha with rfl|ha'
      · exact absurd hl (lt_irrefl _)
      exact absurd (hz a ha').1 hl.asymm
    rcases mem_insert.mp ha with rfl|ha'
    · exact (hz b hb').2.2
    exact hch _ ha' _ hb' hl

end PrefixChoice.Window.Game
