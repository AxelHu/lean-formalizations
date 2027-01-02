module
public import PrefixChoice.PaneGreedy

/-!
# The two finite obstructions at the critical price
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {G : ℕ → ℕ → Prop} {L b : ℕ} {f : Token → α} {S : Finset ℕ}

theorem Deck.chain {bad : ℕ → ℕ} (hd : Deck L h G bad)
    (hm : Monotone bad) (hr : walk (L+1) (tax bad) b ≤ h) :
    ∃ S, #S = b+1 ∧ Chain G S := by
  have hb := (walk_le (L+1) (tax bad) b).trans hr
  let U := (range (h-L)).image (fun x => x+(L+1))
  have hs : ∀ x ∈ U, L < x ∧ x ≤ h := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have := mem_range.mp ha
    omega
  have hu : #U = h-L := by
    unfold U
    rw [card_image_of_injective _ (fun _ _ he => Nat.add_right_cancel he),card_range]
  obtain ⟨Z,_,hh,he⟩ := hd.choose hm b 0 hs (by rwa [Nat.zero_add])
    (by rw [walk,hu]; omega)
  exact ⟨Z,hh,he⟩

variable [Fintype α]

theorem deck_of_profiles (t : Chart α w)
    (he : ∀ j b a, L < j → j < b → b < a → a ≤ h →
      profile t j a = profile t j b → G j b) :
    Deck L h G (pool (Fintype.card α) w) := by
  intro i hi _ V hv
  have hin : Set.InjOn (profile t i) ↑V := by
    intro a ha b hb heq
    obtain ⟨hia,hah,hna⟩ := hv _ ha
    obtain ⟨hib,hbh,hnb⟩ := hv _ hb
    rcases lt_trichotomy a b with lt|eq|gt
    · exact absurd (he _ _ _ hi hia lt hbh heq.symm) hna
    · exact eq
    exact absurd (he _ _ _ hi hib gt hah heq) hnb
  rw [← card_profile,← card_image_iff.mpr hin]
  exact card_le_univ _

/-- If h reaches the (k+1)-st starting position, a closed
table supplies a fan of k+1 pairs. -/
theorem Closed.fan (ht : Closed H t (3+2) 3 h) (hq : 1 ≤ Fintype.card α)
    (hr : walk 1 (tax (pool (Fintype.card α) w)) b ≤ h) :
    ∃ S, #S = b+1 ∧ Fan H t.last S := by
  let G (i j : ℕ) := ¬Visible H (duo t.last 0 ∪ (duo t.last i ∪ duo t.last j))
  have hd : Deck 0 h G (pool (Fintype.card α) w) :=
    deck_of_profiles t fun _ _ _ hi hl hu hx he => ht.force hi hl hu hx he
  obtain ⟨Z,hz,hg⟩ := hd.chain (pool_mono hq w) hr
  refine ⟨Z,hz,ht.1,?_⟩
  intro i hi j hj hn
  rcases lt_or_gt_of_ne hn with lt|gt
  · exact hg i hi j hj lt
  rw [union_comm (duo _ i) (duo _ j)]
  exact hg j hj i hi gt

theorem Closed.height (ht : Closed H t (d+2) d h)
    (hq : 1 ≤ Fintype.card α) (hm : Mesh H (d+2))
    (h1 : 2*L+2 ≤ d) (h2 : d ≤ 2*L+3) (hd : 3 ≤ d) :
    h < walk (L+1) (tax (pool (Fintype.card α) w)) (pool (Fintype.card α) w L) := by
  by_contra! hr
  let G (i j : ℕ) := profile t L i ≠ profile t L j
  have he : Deck L h G (pool (Fintype.card α) w) :=
    deck_of_profiles t fun _ _ _ hi hl hu hx hs hp => ht.no_repeat hm h1 h2 hd hi hl hu hx hp hs
  obtain ⟨Z,hz,hg⟩ := he.chain (pool_mono hq w) hr
  have hin : Set.InjOn (profile t L) ↑Z := by
    intro a ha b hb heq
    rcases lt_trichotomy a b with lt|eq|gt
    · exact absurd heq (hg a ha b hb lt)
    · exact eq
    exact absurd heq.symm (hg b hb a ha gt)
  have hle := card_le_univ (Z.image (profile t L))
  rw [card_image_iff.mpr hin,card_profile,hz] at hle
  omega

end PrefixChoice.Window.Game
