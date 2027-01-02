module
public import PrefixChoice.WindowBound

/-!
# Counting surplus leaves over their distinct parents
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

/-- Identify each leaf with the pair of its old prefix and the intervening word. -/
noncomputable def leaves (T : Finset (ℕ → α)) (n l : ℕ) :=
  T.image fun w => (seg n w,seg l (suffix n w))

theorem pair_inj :
    Function.Injective (fun z : (Fin n → α) × (Fin l → α) => Fin.append z.1 z.2) := by
  intro x y h
  obtain ⟨he,hf⟩ := append_eq_iff.mp h
  exact Prod.ext he hf

theorem leaf_image (T : Finset (ℕ → α)) (n l : ℕ) :
    (leaves T n l).image (fun z => Fin.append z.1 z.2) = nodes T (n+l) := by
  rw [leaves,nodes,image_image]
  exact image_congr (fun w _ => seg_append w n l)

theorem count_leaves (T : Finset (ℕ → α)) (n l : ℕ) :
    #(leaves T n l) = #(nodes T (n+l)) := by
  rw [← leaf_image T n l,card_image_of_injective _ pair_inj]

theorem leaf_fst (T : Finset (ℕ → α)) (n l : ℕ) :
    (leaves T n l).image Prod.fst = nodes T n := by
  rw [leaves,image_image]
  rfl

/-- No short rectangle in the table of old and new words can hold too
many leaves. This uses the cap only at the later time. -/
theorem Mesh.rectangle (hm : Mesh H r) (hc : Capped H T K (n+l))
    {s : Finset ((Fin n → α) × (Fin l → α))} (hs : s ⊆ leaves T n l)
    (hx : #(s.image Prod.fst) ≤ r) (hy : #(s.image Prod.snd) ≤ r) : #s ≤ K := by
  obtain ⟨a,ha⟩ := hm.words _ hx
  obtain ⟨b,hb⟩ := hm.words _ hy
  have hi : s.image (fun z => Fin.append z.1 z.2) ⊆ read H T (Fin.append a b) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    refine mem_filter.mpr ⟨?_,append_hits.mpr
      ⟨ha _ (mem_image_of_mem _ hz),hb _ (mem_image_of_mem _ hz)⟩⟩
    rw [← leaf_image T n l]
    exact mem_image_of_mem _ (hs hz)
  have := (card_le_card hi).trans (hc _ le_rfl _)
  rwa [card_image_of_injective _ pair_inj] at this

variable {U V : Type}

/-- Designate one completion for every represented prefix. -/
theorem representatives [DecidableEq U] (S : Finset (U × V)) (hV : Nonempty V) :
    ∃ f : U → V, ∀ x ∈ S.image Prod.fst, (x,f x) ∈ S := by
  have h (x) (hx : x ∈ S.image Prod.fst) : ∃ y, (x,y) ∈ S := by
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hx
    exact ⟨v,hu⟩
  choose! f hf using h
  exact ⟨f,hf⟩

theorem common_value [DecidableEq V] [Fintype V] {S : Finset U} (f : U → V) (r : ℕ)
    (hs : r * Fintype.card V < #S) :
    ∃ b : V, r ≤ #(S.filter fun x => f x = b) := by
  by_contra! he
  have hu := card_le_mul_card_image_of_maps_to (s := S) (t := univ) (f := f)
    (fun _ _ => mem_univ _) r (fun b _ => (he b).le)
  rw [card_univ] at hu
  exact hs.not_ge hu

end PrefixChoice.Window
