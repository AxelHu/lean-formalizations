module
public import PrefixChoice.FiveLists

/-!
# Intermediate partitions of a finite prefix tree
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable {U V Y : Type}

/-- Between two nested partitions of a nonempty finite set, realize any
intermediate cardinality without modifying either partition. -/
theorem intermediate [DecidableEq U] [DecidableEq V]
    {S : Finset Y} (hs : S.Nonempty) (f : Y → U) (g : Y → V)
    (hfg : ∀ x y, g x = g y → f x = f y)
    (hf : #(S.image f) ≤ r) (hg : r ≤ #(S.image g)) :
    ∃ h : Y → V, #(S.image h) = r ∧
      (∀ x y, g x = g y → h x = h y) ∧
      ∀ x y, x ∈ S → y ∈ S → h x = h y → f x = f y := by
  obtain ⟨y,_⟩ := hs
  have : Nonempty Y := ⟨y⟩
  have he (a) (ha : a ∈ S.image f) : ∃ x ∈ S, f x = a := mem_image.mp ha
  choose! p hp hp' using he
  let R := (S.image f).image (g ∘ p)
  have hR : R ⊆ S.image g := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem g (hp a ha)
  obtain ⟨B,hB,hB',hr⟩ := exists_subsuperset_card_eq hR (card_image_le.trans hf) hg
  let z (x) := if g x ∈ B then x else p (f x)
  let h (x) := g (z x)
  have hz (x) (hx : x ∈ S) : f (z x) = f x := by
    unfold z
    split
    · rfl
    · exact hp' _ (mem_image_of_mem _ hx)
  refine ⟨h,?_,?_,?_⟩
  · suffices S.image h = B by rwa [this]
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      unfold h z
      split
      · assumption
      · exact hB (mem_image_of_mem (g ∘ p) (mem_image_of_mem _ hx))
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hB' hv)
      exact mem_image.mpr ⟨x,hx,by simp [h,z,hv]⟩
  · intro x y hxy
    simp only [h,z,apply_ite g,hxy,hfg x y hxy]
  · intro x y hx hy hxy
    exact (hz x hx).symm.trans ((hfg _ _ hxy).trans (hz y hy))

/-- Coarser prefixes agree whenever the longer prefixes do. -/
theorem seg_shorten {x y : ℕ → α} (hj : j ≤ n) (he : seg n x = seg n y) :
    seg j x = seg j y := by
  funext i
  exact congrFun he (Fin.castLE hj i)

theorem nodes_mono (T : Finset (ℕ → α)) (hj : j ≤ n) : #(nodes T j) ≤ #(nodes T n) := by
  let f (w : Fin n → α) := fun i : Fin j => w (Fin.castLE hj i)
  have hu : nodes T j = (nodes T n).image f := by
    rw [nodes,nodes,image_image]
    rfl
  rw [hu]
  exact card_image_le

theorem first_crossing (hr : 2 ≤ r) (ht : r ≤ #(nodes T n)) :
    ∃ j < n, #(nodes T j) < r ∧ r ≤ #(nodes T (j+1)) := by
  have he : ∃ j, r ≤ #(nodes T j) := ⟨n,ht⟩
  have hj := Nat.find_spec he
  have hn := Nat.find_min' he ht
  have h0 : #(nodes T 0) ≤ 1 := by
    exact card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
  have hpos : 0 < Nat.find he := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hj
    omega
  have hlast : Nat.find he - 1 < Nat.find he := by omega
  refine ⟨Nat.find he - 1,by omega,lt_of_not_ge (Nat.find_min he hlast),?_⟩
  rwa [Nat.sub_add_cancel hpos]

end PrefixChoice.Window
