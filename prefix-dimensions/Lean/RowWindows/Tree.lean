module
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Count

/-!
# Cropping arbitrary binary concatenations of finite words

All letters, including the idle letter, are genuine symbols. A word
is made from a collection of atoms by leaving an interval of idle
letters at a join. Two size constraints are fixed. An arbitrary
additional clearance rule applies to all smaller retained lengths.
-/

@[expose] public section
namespace RowWindows
open List

variable {α : Type*} {e : α} {A : List α → Prop} {D : ℕ → ℕ → Prop}

structure Spaced (D : ℕ → ℕ → Prop) (l r g : ℕ) : Prop where
  small : min l r * min l r ≤ g
  large : max l r ≤ g * g
  rule : ∀ m ≤ max l r, D m g

inductive Made (e : α) (A : List α → Prop) (D : ℕ → ℕ → Prop) : List α → Prop
  | atom {w} (hw : A w) : Made e A D w
  | join {x y g} (hx : Made e A D x) (hy : Made e A D y)
      (h : Spaced D x.length y.length g) :
      Made e A D (x ++ replicate g e ++ y)

/-- A cropped tree. The index is an upper bound on the span of any
remaining atomic word. The join is recorded only when it is seen in full. -/
inductive Window (e : α) (A : List α → Prop) (D : ℕ → ℕ → Prop) :
    ℕ → List α → Prop
  | atom {w v} (hw : A w) (hv : v <:+: w) : Window e A D w.length v
  | empty (m k) : Window e A D m (replicate k e)
  | widen {l m v} (h : Window e A D l v) (hm : l ≤ m) (a b) :
      Window e A D m (replicate a e ++ v ++ replicate b e)
  | join {l r g x y} (hx : Window e A D l x) (hy : Window e A D r y)
      (xl : x.length ≤ l) (yr : y.length ≤ r) (h : Spaced D l r g) :
      Window e A D (l+g+r) (x ++ replicate g e ++ y)

theorem Window.weaken {l m : ℕ} {v : List α} (h : Window e A D l v) (hl : l ≤ m) :
    Window e A D m v := by
  simpa using h.widen hl 0 0

theorem replicate_fragment {w : List α} {g : ℕ} (h : w <:+: replicate g e) :
    w = replicate w.length e := by
  apply eq_replicate_of_mem
  intro a ha
  exact (List.mem_replicate.mp (h.subset ha)).2

theorem suffix_split {v x y : List α} (h : v <:+ x ++ y) :
    v <:+ y ∨ ∃ z, z <:+ x ∧ v = z ++ y := by
  obtain ⟨u, hu⟩ := h
  rcases List.append_eq_append_iff.mp hu with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
  · exact Or.inr ⟨z, ⟨u, hz.symm⟩, he⟩
  · exact Or.inl ⟨z, he.symm⟩

/-- Every substring of a genuine finite construction admits a cropped tree. -/
theorem Made.crop {w : List α} (h : Made e A D w) :
    ∀ {v}, v <:+: w → Window e A D w.length v := by
  induction h with
  | atom hw => exact fun hv => .atom hw hv
  | @join x y g _ _ gap left right =>
    intro v hv
    simp only [List.length_append, List.length_replicate]
    rcases List.infix_append_iff.mp hv with hx | hy | ⟨a,b,rfl,ha,hb⟩
    · rcases List.infix_append_iff.mp hx with h₁ | h₂ | ⟨p,q,rfl,hp,hq⟩
      · exact (left h₁).weaken (by omega)
      · rw [replicate_fragment h₂]
        exact .empty _ _
      · have hq' := replicate_fragment hq.isInfix
        rw [hq']
        simpa using (left hp.isInfix).widen
          (show x.length ≤ x.length+g+y.length by omega) 0 q.length
    · exact (right hy).weaken (by omega)
    · rcases suffix_split ha with h₁ | ⟨z,hz,rfl⟩
      · rw [replicate_fragment h₁.isInfix]
        simpa using (right hb.isInfix).widen
          (show y.length ≤ x.length+g+y.length by omega) a.length 0
      · exact .join (left hz.isInfix) (right hb.isInfix)
          hz.isInfix.length_le hb.isInfix.length_le gap

end RowWindows
