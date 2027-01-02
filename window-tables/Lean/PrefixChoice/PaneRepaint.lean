module
public import PrefixChoice.PaneThreshold

/-!
# Counting single-column failures without a probability space
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {V : Type} [Fintype V] [Fintype α] {A : Finset α} {S : Finset V}

noncomputable def missed (H : α → X → Prop) (S : Finset V) :=
  (univ : Finset (V → α)).filter fun f => Visible H (S.image f)

noncomputable def struck (H : α → X → Prop) (S : Finset V) :=
  (univ : Finset (V → α)).filter fun f => ¬Visible H (S.image f)

theorem cases_column (H : α → X → Prop) (S : Finset V) :
    #(missed H S) + #(struck H S) = Fintype.card (V → α) := by
  unfold missed struck
  rw [card_filter_add_card_filter_not,card_univ]

/-- Force the forbidden symbols on the designated set, retaining
an ordered record of what was overwritten. -/
theorem repaint (hA : ¬Visible H A) (hs : #S = #A) :
    #(missed H S) ≤ #(struck H S) * Fintype.card α ^ #A := by
  let e : S ≃ A := Fintype.equivOfCardEq (by rwa [Fintype.card_coe,Fintype.card_coe])
  let fix (f : V → α) (x : V) := if hp : x ∈ S then (e ⟨x,hp⟩).val else f x
  let save (f : V → α) (x : S) := f x.val
  have hx (f : V → α) : fix f ∈ struck H S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro he
    apply hA
    apply he.mono
    intro a ha
    let x := e.symm ⟨a,ha⟩
    refine mem_image.mpr ⟨x.val,x.property,?_⟩
    simp only [fix,dite_eq_left x.property]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)
  have hin : Function.Injective (fun f => (fix f,save f)) := by
    intro f g he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    funext x
    by_cases h : x ∈ S
    · exact congrFun h2 ⟨x,h⟩
    simpa only [fix,dite_eq_right h] using congrFun h1 x
  have ht : #(missed H S) ≤ #(struck H S ×ˢ (univ : Finset (S → α))) :=
    card_le_card_of_injOn (fun f => (fix f,save f))
      (fun f _ => mem_product.mpr ⟨hx f,mem_univ _⟩) hin.injOn
  rwa [card_product,card_univ,Fintype.card_fun,Fintype.card_coe,hs] at ht

omit [Fintype α] in
theorem choices_card (V : Type) [Fintype V] (k : ℕ) :
    #(powersetCard k (univ : Finset V)) ≤ Fintype.card V ^ k := by
  let tab (f : Fin k → V) := univ.image f
  have he : powersetCard k (univ : Finset V) ⊆ univ.image tab := by
    intro s hs
    let e : Fin k ≃ s := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,Fintype.card_coe,(mem_powersetCard.mp hs).2])
    refine mem_image.mpr ⟨fun i => (e i).val,mem_univ _,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (e i).property
    intro hx
    exact mem_image.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,
      congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  refine (card_le_card he).trans (card_image_le.trans ?_)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin]

end PrefixChoice.Window.Game
