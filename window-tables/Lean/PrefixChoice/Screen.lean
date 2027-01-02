module
public import PrefixChoice.Surplus

/-!
# Detecting an obstruction in a fixed set of rows
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable {Y : Type}

def Visible (H : α → X → Prop) (S : Finset α) := ∃ b, ∀ x ∈ S, H x b

theorem Visible.mono {s t : Finset α} (h : Visible H s) (ht : t ⊆ s) : Visible H t := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun _ hx => hb _ (ht hx)⟩

/-- A formulation that also makes sense for row labels other than the words
themselves. Columns are indexed from zero through n inclusive. -/
def Screen (H : α → X → Prop) (S : Finset Y) (f : ℕ → Y → α) (K n : ℕ) :=
  ∀ D ⊆ S, (∀ i ≤ n, Visible H (D.image (f i))) → #D ≤ K

def col (n i : ℕ) (x : Fin (n+1) → α) := x ⟨min i n,by omega⟩

theorem Capped.screen (hc : Capped H T K (n+1)) :
    Screen H (nodes T (n+1)) (col n) K n := by
  intro D hd hv
  have h (i : Fin (n+1)) := hv i.val (by omega)
  unfold Visible at h
  choose b hb using h
  have hs : D ⊆ read H T b := by
    intro x hx
    refine mem_filter.mpr ⟨hd hx,fun i => hb i _ ?_⟩
    have he : col n i.val x = x i := by
      apply congrArg x
      exact Fin.ext (min_eq_left (by omega))
    rw [← he]
    exact mem_image_of_mem _ hx
  exact (card_le_card hs).trans (hc _ le_rfl _)

/-- In a heavy last-letter class outside D, two rows agree on the entire
short suffix. No separation between their earlier coordinates is needed. -/
theorem heavy_suffix [Fintype α] [DecidableEq Y]
    {S D : Finset Y} {f : ℕ → Y → α} {s : ℕ} {e : α}
    (h : Fintype.card α ^ (n-s) + #D < #(S.filter fun x => f n x = e)) :
    ∃ U ⊆ S, #U = 2 ∧ Disjoint D U ∧ (∀ x ∈ U, f n x = e) ∧
      ∀ i, s ≤ i → i < n → #(U.image (f i)) ≤ 1 := by
  let W := (S.filter fun x => f n x = e) \ D
  let tail (x : Y) (i : Fin (n-s)) := f (s+i.val) x
  have hw : #(univ : Finset (Fin (n-s) → α)) < #W := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    exact lt_of_lt_of_le (show _ < #(S.filter fun x => f n x = e) - #D by omega)
      (le_card_sdiff _ _)
  obtain ⟨u,hu,v,hv,hd,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hw (f := tail) (fun _ _ => mem_univ _)
  have hp : ({u,v} : Finset Y) ⊆ W := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hu
    · exact hv
  refine ⟨{u,v},hp.trans (sdiff_subset.trans (filter_subset _ _)),card_pair hd,
    disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp (hp hy)).2 hx),
    fun x hx => (mem_filter.mp (mem_sdiff.mp (hp hx)).1).2,?_⟩
  intro i hi hin
  have hvu : f i u = f i v := by
    have hf := congrFun he (⟨i-s,by omega⟩ : Fin (n-s))
    simpa only [tail,Nat.add_sub_of_le hi] using hf
  simp [hvu]

end PrefixChoice.Window
