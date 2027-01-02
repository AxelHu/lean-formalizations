module
public import PrefixChoice.PaneAmplify

/-!
# A logarithmic-length word separating all forbidden sublists
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {V : Type} {b u : ℕ} {A : Finset α}

def Separates (H : α → X → Prop) (r n : ℕ) (f : ℕ → V → α) :=
  ∀ S : Finset V, #S = r+1 → ∃ i < n, ¬Visible H (S.image (f i))

theorem find_word [Fintype α] [Fintype V]
    (hq : 0 < Fintype.card α) (hu : 0 < u)
    (hA : ¬Visible H A) (ha : #A = r+1) (hv : Fintype.card V ≤ 2^(6*b*u)) :
    ∃ f : ℕ → V → α, Separates H r (toll (Fintype.card α) #A b * u) f := by
  let m := toll (Fintype.card α) #A b * u
  let D := powersetCard #A (univ : Finset V)
  let U := D.biUnion fun S => missAll H S m
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hq
  have hsmall : #U < Fintype.card (Fin m → V → α) := by
    rcases D.eq_empty_or_nonempty with hd|hd
    · have ht : U = ∅ := by simp [U,hd]
      rw [ht,card_empty]
      exact Fintype.card_pos_iff.mpr ⟨fun _ _ => a⟩
    obtain ⟨S,hS,hmax⟩ := D.exists_max_image (fun s => #(missAll H s m)) hd
    have he := inexpensive hq hu hA (mem_powersetCard.mp hS).2 hv
    refine lt_of_le_of_lt (card_biUnion_le.trans ?_) he
    refine le_trans (sum_le_sum hmax) ?_
    rw [sum_const]
    exact Nat.mul_le_mul_right _ (choices_card V #A)
  obtain ⟨y,hy⟩ : ∃ y, y ∉ U := by
    by_contra! he
    exact hsmall.not_ge ((card_univ (α := Fin m → V → α)).symm.le.trans
      (card_le_card (show univ ⊆ U from fun {x} _ => he x)))
  refine ⟨fun i => if hi : i < m then y ⟨i,hi⟩ else fun _ => a,?_⟩
  intro S hS
  by_contra! hh
  apply hy
  have hd : S ∈ D := mem_powersetCard.mpr ⟨subset_univ _,hS.trans ha.symm⟩
  refine mem_biUnion.mpr ⟨S,hd,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro j
  simpa only [dite_eq_left j.isLt] using hh j.val j.isLt

/-- The constant depends on the forbidden set size and the bit depth,
and is linear in the latter up to a factor depending on r. -/
def lengthFactor (r b : ℕ) := toll (r+1) (r+1) b

theorem guard_word [Fintype V] (hu : 0 < u)
    (hA : ¬Visible H A) (ha : #A = r+1) (hv : Fintype.card V ≤ 2^(6*b*u)) :
    ∃ f : ℕ → V → α, Separates H r (lengthFactor r b * u) f := by
  let H' (a : A) (x : X) := H a.val x
  have hb : ¬Visible H' univ := by
    rintro ⟨x,hx⟩
    exact hA ⟨x,fun a ha => hx ⟨a,ha⟩ (mem_univ _)⟩
  have hc : Fintype.card A = r+1 := (Fintype.card_coe _).trans ha
  obtain ⟨g,hg⟩ := find_word (show 0 < Fintype.card A by omega) hu hb
    ((card_univ (α := ↥A)).trans hc) hv
  rw [card_univ,hc] at hg
  refine ⟨fun i x => (g i x).val,?_⟩
  intro s hs
  obtain ⟨i,hi,he⟩ := hg s hs
  refine ⟨i,hi,?_⟩
  rintro ⟨x,hx⟩
  apply he
  refine ⟨x,?_⟩
  intro a ha'
  simp only [mem_image] at ha'
  obtain ⟨v,hv',rfl⟩ := ha'
  exact hx _ (mem_image_of_mem _ hv')

end PrefixChoice.Window.Game
