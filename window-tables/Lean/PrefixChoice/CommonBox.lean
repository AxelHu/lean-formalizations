module
public import PrefixChoice.Windows

/-!
# Combining lists supported on different branches
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

/-- Any group of at most r old prefixes can be read together. The suffix test
has to be *the same* for all of them. -/
theorem Mesh.combine (hm : Mesh H r) (s : Finset (Fin n → α)) (hs : s ⊆ nodes T n)
    (hr : #s ≤ r) (c : Fin l → X) :
    ∃ b : Fin n → X, ∑ x ∈ s, #(read H (tails T x) c) ≤
      #(read H T (Fin.append b c)) := by
  obtain ⟨b,hb⟩ := hm.words _ hr
  refine ⟨b,?_⟩
  rw [count_read]
  exact sum_le_sum_of_subset fun x hx => mem_filter.mpr ⟨hs hx,hb x hx⟩

theorem Mesh.amplify (hm : Mesh H r) (s : Finset (Fin n → α)) (hs : s ⊆ nodes T n)
    (hr : r ≤ #s) (c : Fin l → X) (h : ℕ)
    (ht : ∀ x ∈ s, h ≤ #(read H (tails T x) c)) :
    ∃ b : Fin n → X, r*h ≤ #(read H T (Fin.append b c)) := by
  obtain ⟨t,hst,ht'⟩ := exists_subset_card_eq hr
  obtain ⟨b,hb⟩ := hm.combine t (hst.trans hs) ht'.le c
  refine ⟨b,le_trans ?_ hb⟩
  calc
    _ = ∑ _x ∈ t, h := by simp [ht']
    _ ≤ _ := sum_le_sum fun x hx => ht x (hst hx)

noncomputable def many (H : α → X → Prop) (T : Finset (ℕ → α))
    (n h : ℕ) (c : Fin j → X) :=
  (nodes T n).filter fun x => h < #(read H (tails T x) c)

theorem Mesh.common_bound (hm : Mesh H r) (hc : Capped H T K (n+l))
    (hj : j ≤ l) {h : ℕ} (hk : K < r*(h+1)) (c : Fin j → X) :
    #(many H T n h c) < r := by
  by_contra! he
  obtain ⟨b,hb⟩ := hm.amplify _ (filter_subset _ _) he c (h+1)
    (fun _ hx => (mem_filter.mp hx).2)
  exact hk.not_ge (hb.trans (hc _ (Nat.add_le_add_left hj _) _))

/-- If each branch supplies its own test of length l, more than
(r−1) · |X|^l possible branches force an r-fold increase at the *same level*. -/
theorem Mesh.choose_common [Fintype X] (hm : Mesh H r) (hr : 0 < r)
    (hs : (r-1) * Fintype.card X ^ l < #(nodes T n)) (h : ℕ)
    (ht : ∀ x ∈ nodes T n, ∃ c : Fin l → X, h ≤ #(read H (tails T x) c)) :
    ∃ b : Fin (n+l) → X, r*h ≤ #(read H T b) := by
  obtain ⟨b₀,_⟩ := hm ∅ (by simp)
  have : Nonempty X := ⟨b₀⟩
  choose! f hf using ht
  let s (b : Fin l → X) := (nodes T n).filter fun x => f x = b
  by_cases he : ∃ b, r ≤ #(s b)
  · obtain ⟨b,hb⟩ := he
    obtain ⟨a,ha⟩ := hm.amplify _ (filter_subset _ _) hb b h (by
      intro x hx
      obtain ⟨hx',heq⟩ := mem_filter.mp hx
      rw [← heq]
      exact hf x hx')
    exact ⟨_,ha⟩
  · push Not at he
    have hu := card_le_mul_card_image_of_maps_to (s := nodes T n)
      (t := univ) (f := f) (fun _ _ => mem_univ _) (r-1)
      (fun b _ => show #(s b) ≤ r - 1 by have := he b; omega)
    rw [card_univ,Fintype.card_fun,Fintype.card_fin] at hu
    exact (hs.not_ge hu).elim

/-- A suffix drawn from a tree starting at the root is still a genuine word.
This identity lets the same argument run through any number of cut levels. -/
theorem tail_tail (T : Finset (ℕ → α)) (x : Fin n → α) (y : Fin l → α) :
    tails (tails T x) y = tails T (Fin.append x y) := by
  ext w
  constructor
  · intro hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨ht,hy⟩ := mem_filter.mp hz
    obtain ⟨t,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨ht',hx⟩ := mem_filter.mp hu
    refine mem_image.mpr ⟨t,mem_filter.mpr ⟨ht',?_⟩,?_⟩
    · rw [← hx, ← hy,seg_append]
    · funext i
      simp only [suffix, Nat.add_assoc]
  · intro hw
    obtain ⟨t,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨ht,he⟩ := mem_filter.mp hu
    rw [← seg_append t n l,append_eq_iff] at he
    refine mem_image.mpr ⟨suffix n t,mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_filter.mpr ⟨ht,he.1⟩),he.2⟩,?_⟩
    funext i
    simp only [suffix,Nat.add_assoc]

end PrefixChoice.Window
