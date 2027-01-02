module
public import PrefixChoice.PaneClock

/-!
# Old pairs can be renumbered without changing a test
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

noncomputable def renumber (J : Finset Slot) (b : Slot) : Slot :=
  (b.1, if hb : b ∈ J then (J.equivFin ⟨b,hb⟩).val else 0)

theorem renumber_inj (J : Finset Slot) : Set.InjOn (renumber J) ↑J := by
  intro a ha b hb he
  have hh := congrArg Prod.snd he
  have he' : J.equivFin ⟨a,ha⟩ = J.equivFin ⟨b,hb⟩ := by
    apply Fin.ext
    simpa only [renumber,dite_eq_left (show a ∈ J from ha),dite_eq_left (show b ∈ J from hb)] using hh
  exact congrArg Subtype.val (J.equivFin.injective he')

theorem seen_renumber (e : Token) (J : Finset Slot) (i : ℕ) :
    seen e (J.image (renumber J)) i = seen e J i := by
  unfold seen old
  rw [filter_image,image_image]
  rfl

theorem fee_renumber (t : Chart α w) (e : Token) (J : Finset Slot) (i : ℕ) :
    fee t e (J.image (renumber J)) i ≤ fee t e J i := by
  unfold fee here inner
  rw [seen_renumber,filter_image,filter_image]
  have hx : #((here J i).image (renumber J)) ≤ #(here J i) := card_image_le
  have hy : #((inner J i).image (renumber J)) ≤ #(inner J i) := card_image_le
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hx)) hy) le_rfl

theorem Closed.unbounded_slots (ht : Closed H t r d h)
    (he : e.1 ≤ h+1) (hs : e.1 = h+1 → e.2 = false)
    (hn : #J + 1 = d) (hslot : ∀ b ∈ J, 0 < b.1 ∧ b.1 < e.1)
    (hc : ∀ i, 0 < i → i < e.1 → fee t e J i ≤ r)
    (hv : Visible H (finalLetters t.last e J)) : False := by
  apply ht.2 e (J.image (renumber J))
  refine ⟨he,hs,?_,?_,fun i hi hl => (fee_renumber t e J i).trans (hc i hi hl),?_⟩
  · rwa [card_image_iff.mpr (renumber_inj J)]
  · intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    refine ⟨(hslot y hy).1,(hslot y hy).2,?_⟩
    simp only [renumber,dite_eq_left hy]
    exact (J.equivFin ⟨y,hy⟩).isLt.trans_le (by omega)
  unfold finalLetters
  rw [seen_renumber]
  exact hv

end PrefixChoice.Window.Game
