module
public import CommutingLifts.LieVerticesFlagBasis

/-!
# Assembling the matching on an initial region and disjoint upper regions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {D : Type} [PartialOrder D] {l r : D}

structure Layer (p : Chain l r → Prop) where
  key : ∀ x, p x → ℕ
  point : ∀ x, p x → Option D
  mono : ∀ x y (hx : p x) (hy : p y), x.val ⊆ y.val → key x hx ≤ key y hy
  same : ∀ x y (hx : p x) (hy : p y), x.val ⊆ y.val → key x hx = key y hy →
    point x hx = point y hy ∧ (point x hx = none → x = y)
  toggle : ∀ x (hx : p x) i, point x hx = some i →
    ∃ y, ∃ hy : p y, Flip i x y ∧ key x hx = key y hy ∧ point y hy = some i

namespace Layer

variable {I : Type} {hit : I → Chain l r → Prop}
    (unique : ∀ {i j : I} {x}, hit i x → hit j x → i = j)
    (up : ∀ {i : I} {x y : Chain l r}, hit i x → x.val ⊆ y.val → hit i y)

abbrev Miss (hit : I → Chain l r → Prop) (x : Chain l r) := ¬ ∃ i, hit i x

variable (a : Layer (Miss hit)) (b : ∀ i, Layer (hit i))

def evalAt {B : Type} (f : ∀ x, Miss hit x → B) (g : ∀ i x, hit i x → B)
    (x : Chain l r) :=
  if h : ∃ i, hit i x then g h.choose x h.choose_spec else f x h

theorem at_miss {B : Type} (f : ∀ x, Miss hit x → B) (g : ∀ i x, hit i x → B)
    {x} (hx : Miss hit x) : evalAt f g x = f x hx := dite_eq_right hx

include unique in
theorem at_hit {B : Type} (f : ∀ x, Miss hit x → B) (g : ∀ i x, hit i x → B)
    {x i} (hx : hit i x) : evalAt f g x = g i x hx := by
  have h : ∃ j, hit j x := ⟨i,hx⟩
  rw [evalAt,dite_eq_left h]
  congr 1
  exact unique h.choose_spec hx

variable [Fintype D]

def limit := (univ : Finset {x // Miss hit x}).sup fun y => a.key y.val y.property

theorem bound {x} (hx : Miss hit x) : a.key x hx ≤ a.limit :=
  le_sup (f := fun y : {x // Miss hit x} => a.key y.val y.property)
    (mem_univ (⟨x,hx⟩ : {x // Miss hit x}))

def glue (unique : ∀ {i j : I} {x}, hit i x → hit j x → i = j)
    (up : ∀ {i : I} {x y : Chain l r}, hit i x → x.val ⊆ y.val → hit i y)
    (a : Layer (Miss hit)) (b : ∀ i, Layer (hit i)) : Rule l r where
  key := evalAt a.key (fun i x h => a.limit + 1 + (b i).key x h)
  point := evalAt a.point (fun i => (b i).point)
  monotone x y h := by
    by_cases hx : ∃ i, hit i x
    · obtain ⟨i,hi⟩ := hx
      rw [at_hit (hit := hit) unique _ _ hi,at_hit (hit := hit) unique _ _ (up hi h)]
      exact Nat.add_le_add_left ((b i).mono _ _ hi _ h) _
    · rw [at_miss _ _ hx]
      by_cases hy : ∃ i, hit i y
      · obtain ⟨i,hi⟩ := hy
        rw [at_hit (hit := hit) unique _ _ hi]
        have := a.bound hx
        omega
      · rw [at_miss _ _ hy]
        exact a.mono x y hx hy h
  same x y h e := by
    by_cases hx : ∃ i, hit i x
    · obtain ⟨i,hi⟩ := hx
      rw [at_hit (hit := hit) unique _ _ hi,at_hit (hit := hit) unique _ _ (up hi h)] at e ⊢
      exact (b i).same _ _ hi _ h (Nat.add_left_cancel e)
    · rw [at_miss _ _ hx] at e ⊢
      by_cases hy : ∃ i, hit i y
      · obtain ⟨i,hi⟩ := hy
        rw [at_hit (hit := hit) unique _ _ hi] at e
        have := a.bound hx
        omega
      · rw [at_miss _ _ hy] at e ⊢
        exact a.same x y hx hy h e
  toggle x i e := by
    by_cases hx : ∃ i, hit i x
    · obtain ⟨j,hj⟩ := hx
      rw [at_hit (hit := hit) unique _ _ hj] at e
      obtain ⟨y,hy,h,hk,hp⟩ := (b j).toggle _ hj i e
      refine ⟨y,h,?_,?_⟩
      · rw [at_hit (hit := hit) unique _ _ hj,at_hit (hit := hit) unique _ _ hy,hk]
      · rw [at_hit (hit := hit) unique _ _ hy,hp]
    · rw [at_miss _ _ hx] at e
      obtain ⟨y,hy,h,hk,hp⟩ := a.toggle _ hx i e
      refine ⟨y,h,?_,?_⟩
      · rw [at_miss _ _ hx,at_miss _ _ hy,hk]
      · rw [at_miss _ _ hy,hp]

theorem point_hit {i x} (hx : hit i x) :
    (glue (hit := hit) unique up a b).point x = (b i).point x hx :=
  at_hit (hit := hit) unique a.point (fun j => (b j).point) hx

theorem point_miss {x} (hx : Miss hit x) :
    (glue (hit := hit) unique up a b).point x = a.point x hx :=
  at_miss (hit := hit) a.point (fun j => (b j).point) hx

end Layer
end Flags

end LieVertices

end
end CommutingLifts
