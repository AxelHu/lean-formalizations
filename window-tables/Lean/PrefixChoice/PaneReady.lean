module
public import PrefixChoice.PaneBands

/-!
# Closed tables up to the two constructive stopping times
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


/-- Pairwise forbidden triples of pairs, with one common anchor. -/
def Fan (H : α → X → Prop) (f : Token → α) (S : Finset ℕ) :=
  f (0,false) ≠ f (0,true) ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬Visible H (duo f 0 ∪ (duo f i ∪ duo f j))

variable {L b : ℕ} {f : Token → α} {S : Finset ℕ} [Fintype α]

theorem Fan.build (hc : Fan H f S) (hw : Monotone w) (hq : 1 ≤ Fintype.card α)
    (hy : h < walk 1 (shortStep (Fintype.card α) w) #S) :
    ∃ t : Chart α w, Closed H t (3+2) 3 h := by
  obtain ⟨B,hB,hb⟩ := seven_room hw hq hy
  let v (i : ℕ) := if hp : B i < #S then (S.equivFin.symm ⟨B i,hp⟩).val else 0
  let R (i : ℕ) := if i = 0 then 0 else v i
  let g : Token → α := fun x => f (R x.1,x.2)
  have hr (i : ℕ) (hi : 0 < i) (hu : i ≤ h) :
      R i = (S.equivFin.symm ⟨B i,hb i hi hu⟩).val := by
    simp only [R,v,hi.ne',ite_false,dite_eq_left (hb i hi hu)]
  have he (i : ℕ) : duo g i = duo f (R i) := rfl
  refine ⟨_,closed_seven (t := paint w g _) hc.1 (hB.sealedAt g) ?_⟩
  intro i j hi hl hh hn
  change ¬Visible H (duo g 0 ∪ (duo g i ∪ duo g j))
  rw [he,he,he,hr i hi (hl.le.trans hh),hr j (hi.trans hl) hh]
  apply hc.2 _ (Subtype.property _) _ (Subtype.property _)
  intro heq
  exact hn (congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext heq)))

theorem build_inner (h0 : f (0,false) ≠ f (0,true))
    (hw : Monotone w) (hq : 1 ≤ Fintype.card α)
    (hL : 1 ≤ L) (hd : 2*L+1 < d)
    (hb : b = wideStep (Fintype.card α) w L) (hp : 0 < b)
    (hf : ∀ i, 0 < i → i < L → 2*L ≤ Fintype.card α ^ w i)
    (hy : h < walk L (wideStep (Fintype.card α) w) b) :
    ∃ t : Chart α w, Closed H t (d+2) d h := by
  obtain ⟨_,hv⟩ := wide_room hw hq hb hf hy
  exact ⟨_,closed_interior (t := paint w f _) h0 (hv.exterior f hp) (hv.interior f) hL hd⟩

end PrefixChoice.Window.Game
