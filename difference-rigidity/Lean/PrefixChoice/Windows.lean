module
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin

/-!
# Prefix sets, their tails and coordinate lists
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

/-- Coordinates by themselves must be able to hold any set of at most r letters. -/
def Mesh (H : α → X → Prop) (r : ℕ) : Prop :=
  ∀ s : Finset α, #s ≤ r → ∃ b, ∀ a ∈ s, H a b

def seg (n : ℕ) (w : ℕ → α) : Fin n → α := fun i => w i.val

def suffix (n : ℕ) (w : ℕ → α) : ℕ → α := fun i => w (n + i)

noncomputable def nodes (T : Finset (ℕ → α)) (n : ℕ) :=
  T.image (seg n)

noncomputable def tails (T : Finset (ℕ → α)) (x : Fin n → α) :=
  (T.filter fun w => seg n w = x).image (suffix n)

def hits (H : α → X → Prop) (x : Fin n → α) (b : Fin n → X) := ∀ i, H (x i) (b i)

noncomputable def read (H : α → X → Prop) (T : Finset (ℕ → α)) (b : Fin n → X) :=
  (nodes T n).filter fun x => hits H x b

def Capped (H : α → X → Prop) (T : Finset (ℕ → α)) (K n : ℕ) : Prop :=
  ∀ j, j ≤ n → ∀ b : Fin j → X, #(read H T b) ≤ K

theorem Capped.shorten (h : Capped H T K n) (hl : l ≤ n) : Capped H T K l :=
  fun j hj => h j (hj.trans hl)

theorem Mesh.words (h : Mesh H r) (s : Finset (Fin n → α)) (hs : #s ≤ r) :
    ∃ b : Fin n → X, ∀ x ∈ s, hits H x b := by
  have aux (i : Fin n) := h (s.image fun x => x i) (card_image_le.trans hs)
  choose b hb using aux
  exact ⟨b, fun x hx i => hb i _ (mem_image_of_mem _ hx)⟩

theorem Mesh.direct (h : Mesh H r) (hc : Capped H T K n) (hK : K < r) :
    #(nodes T n) ≤ K := by
  by_contra! he
  obtain ⟨s,hs,hs'⟩ := exists_subset_card_eq he
  obtain ⟨b,hb⟩ := h.words s (hs' ▸ hK)
  have hi : s ⊆ read H T b := fun x hx => mem_filter.mpr ⟨hs hx,hb _ hx⟩
  have := (card_le_card hi).trans (hc n le_rfl b)
  omega

theorem seg_append (w : ℕ → α) (n l : ℕ) :
    Fin.append (seg n w) (seg l (suffix n w)) = seg (n+l) w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

theorem append_eq_iff {x y : Fin n → α} {u v : Fin l → α} :
    Fin.append x u = Fin.append y v ↔ x = y ∧ u = v := by
  refine ⟨fun h => ⟨?_,?_⟩, by rintro ⟨rfl,rfl⟩; rfl⟩
  · funext i
    simpa only [Fin.append_left] using congrFun h (Fin.castAdd l i)
  · funext i
    simpa only [Fin.append_right] using congrFun h (Fin.natAdd n i)

theorem append_hits {x : Fin n → α} {u : Fin l → α} {b : Fin n → X} {c : Fin l → X} :
    hits H (Fin.append x u) (Fin.append b c) ↔ hits H x b ∧ hits H u c := by
  constructor
  · intro h
    constructor
    · intro i
      simpa only [Fin.append_left] using h (Fin.castAdd l i)
    · intro i
      simpa only [Fin.append_right] using h (Fin.natAdd n i)
  · rintro ⟨hx,hu⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hx j
    · simpa only [Fin.append_right] using hu j

theorem append_mem {x : Fin n → α} {u : Fin l → α} (hu : u ∈ nodes (tails T x) l) :
    Fin.append x u ∈ nodes T (n+l) := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  obtain ⟨w,hf,rfl⟩ := mem_image.mp hz
  obtain ⟨hw,rfl⟩ := mem_filter.mp hf
  rw [seg_append]
  exact mem_image_of_mem _ hw

theorem count_join (s : Finset (Fin n → α)) (t : (Fin n → α) → Finset (Fin l → α)) :
    #(s.biUnion fun x => (t x).image (Fin.append x)) = ∑ x ∈ s, #(t x) := by
  rw [card_biUnion]
  · refine sum_congr rfl fun x _ => card_image_of_injective _ ?_
    exact fun _ _ he => (append_eq_iff.mp he).2
  · intro x _ y _ h
    refine disjoint_left.mpr fun z hx hy => ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,he⟩ := mem_image.mp hy
    exact h (append_eq_iff.mp he.symm).1

theorem count_nodes (T : Finset (ℕ → α)) (n l : ℕ) :
    #(nodes T (n+l)) = ∑ x ∈ nodes T n, #(nodes (tails T x) l) := by
  rw [← count_join]
  apply congrArg Finset.card
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    refine mem_biUnion.mpr ⟨seg n w,mem_image_of_mem _ hw,?_⟩
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_image_of_mem _
      (mem_filter.mpr ⟨hw,rfl⟩)),seg_append w n l⟩
  · intro hz
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact append_mem hu

theorem count_read (H : α → X → Prop) (T : Finset (ℕ → α)) (b : Fin n → X)
    (c : Fin l → X) :
    #(read H T (Fin.append b c)) = ∑ x ∈ read H T b, #(read H (tails T x) c) := by
  rw [← count_join]
  apply congrArg Finset.card
  ext z
  constructor
  · intro hz
    obtain ⟨hp,hz⟩ := mem_filter.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    rw [← seg_append w n l,append_hits] at hz
    refine mem_biUnion.mpr ⟨seg n w,mem_filter.mpr ⟨mem_image_of_mem _ hw,hz.1⟩,?_⟩
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_image_of_mem _
      (mem_filter.mpr ⟨hw,rfl⟩)),hz.2⟩,seg_append w n l⟩
  · intro hz
    obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hv⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨append_mem hu,append_hits.mpr ⟨(mem_filter.mp hx).2,hv⟩⟩

end PrefixChoice.Window
