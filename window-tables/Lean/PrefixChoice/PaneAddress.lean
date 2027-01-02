module
public import PrefixChoice.PaneGrid

/-!
# Rows visible at the latest represented split
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


/-- Label a leaf by its old identity and its child bit. -/
def inside (D : Finset Token) (m : ℕ) := ∀ x ∈ D, x.1 < m

def Twins (D : Finset Token) (s : ℕ) := (s,false) ∈ D ∧ (s,true) ∈ D

def Latest (D : Finset Token) (s : ℕ) := Twins D s ∧ ∀ a, Twins D a → a ≤ s

variable {D : Finset Token} {s a : ℕ} {x y : Token}

theorem twins_of_bits (hx : x ∈ D) (hy : y ∈ D) (he : x.1 = y.1)
    (hne : x.2 ≠ y.2) : Twins D x.1 := by
  rcases x with ⟨x,c⟩
  rcases y with ⟨y,u⟩
  change x = y at he
  subst y
  cases c <;> cases u
  · exact absurd rfl hne
  · exact ⟨hx,hy⟩
  · exact ⟨hy,hx⟩
  exact absurd rfl hne

theorem latest_or (D : Finset Token) :
    Set.InjOn (Prod.fst : Token → ℕ) ↑D ∨ ∃ s, Latest D s := by
  by_cases h : ∃ a, Twins D a
  · right
    obtain ⟨a,ha⟩ := h
    let U := (D.image Prod.fst).filter (Twins D)
    have hv (a) (ha : Twins D a) : a ∈ U :=
      mem_filter.mpr ⟨mem_image_of_mem Prod.fst ha.1,ha⟩
    have hu : U.Nonempty := ⟨a,hv _ ha⟩
    exact ⟨U.max' hu,(mem_filter.mp (U.max'_mem hu)).2,fun b hb =>
      le_max' _ _ (hv _ hb)⟩
  left
  intro x hx y hy he
  exact Prod.ext he (by_contradiction fun hne => h ⟨_,twins_of_bits hx hy he hne⟩)

def bitAt (s : ℕ) (x : Token) := if x.1 ≤ s then x.2 else false

/-- Each represented row in the star is a separate slot. Inner
pairs share a slot. At the current split there is a single slot zero. -/
def address (h s j : ℕ) (x : Token) : Row :=
  ((j,if j = 0 then 0 else twin x.1 (if j = h+1 then bitAt s x else false)),
    if j = h+1 then false else bitAt s x)

namespace Grid
variable (G : Grid)

noncomputable def view (h s : ℕ) (x : Token) := address h s (G.level s x.1) x

theorem view_level (h s : ℕ) (x : Token) :
    (G.view h s x).1.1 = G.level s x.1 := rfl

theorem view_now (h s : ℕ) (c : Bool) : G.view h s (s,c) = (top,c) := by
  simp [view,address,G.zero.mpr (rfl : s = s),top,bitAt]

theorem view_equal (he : G.view h s x = G.view h s y) :
    x.1 = y.1 ∧ bitAt s x = bitAt s y := by
  have hj : G.level s x.1 = G.level s y.1 := congrArg (fun b : Row => b.1.1) he
  have h2 := congrArg (fun b : Row => b.1.2) he
  have h3 := congrArg Prod.snd he
  by_cases h0 : G.level s y.1 = 0
  · refine ⟨(G.zero.mp (hj.trans h0)).symm.trans (G.zero.mp h0),?_⟩
    simpa [view,address,hj,h0] using h3
  by_cases hh : G.level s y.1 = h+1
  · have ht : twin x.1 (bitAt s x) = twin y.1 (bitAt s y) := by
      simpa [view,address,hj,hh] using h2
    have hr := twin_read x.1 (bitAt s x)
    rw [ht,twin_read] at hr
    exact Prod.mk.inj hr.symm
  have ht : twin x.1 false = twin y.1 false := by
    simpa [view,address,hj,h0,hh] using h2
  have hr := twin_read x.1 false
  rw [ht,twin_read] at hr
  exact ⟨(Prod.mk.inj hr.symm).1,by simpa [view,address,hj,hh] using h3⟩

theorem view_inj (hh : Latest D s) (h : ℕ) : Set.InjOn (G.view h s) ↑D := by
  intro x hx y hy he
  obtain ⟨hx',hb⟩ := G.view_equal he
  apply Prod.ext hx'
  by_contra hne
  have hl := hh.2 _ (twins_of_bits hx hy hx' hne)
  exact hne (by simpa only [bitAt,← hx',hl,ite_true] using hb)

theorem real_rows (hs : s < m) (hd : inside D m) (hu : m ≤ G.size (h+1)) :
    Legit (D.image (G.view h s)) h := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [view_level]
  refine ⟨G.level_root hs (hd _ hx) hu,fun he => ?_,fun he => ?_⟩
  · simp [view,address,he,top]
  simp [view,address,he]

theorem current_rows (ht : Twins D s) (h : ℕ) :
    both {top} ⊆ D.image (G.view h s) := by
  intro x hx
  have he := mem_singleton.mp (mem_both.mp hx)
  have hi : (s,x.2) ∈ D := by cases x.2 <;> [exact ht.1; exact ht.2]
  exact mem_image.mpr ⟨_,hi,by rw [view_now,← he]⟩

end Grid

end PrefixChoice.Window.Game
