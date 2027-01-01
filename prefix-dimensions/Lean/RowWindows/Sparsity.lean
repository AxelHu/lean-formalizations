module
public import RowWindows.Tree

/-!
# The cost of selecting one visible atom

The bound is K times the number of edited sites at most n + K (2K^4 + K^2).
The first step entering a right child locates a long quiet prefix unless
the whole surviving initial portion agrees with an idle-padded atom.
-/

@[expose] public section
namespace RowWindows
open List

variable {α : Type*} [DecidableEq α] {e : α} {A : List α → Prop} {D : ℕ → ℕ → Prop}

def cost (e : α) (w : List α) : ℕ := w.length - w.count e

theorem cost_le (e : α) (w : List α) : cost e w ≤ w.length :=
  Nat.sub_le _ _

@[simp] theorem cost_idle (e : α) (n : ℕ) : cost e (replicate n e) = 0 := by
  simp [cost]

@[simp] theorem cost_append (e : α) (x y : List α) :
    cost e (x ++ y) = cost e x + cost e y := by
  have hx : x.count e ≤ x.length := List.count_le_length
  have hy : y.count e ≤ y.length := List.count_le_length
  simp only [cost, length_append, count_append]
  omega

theorem cost_zero {x : List α} (h : cost e x = 0) : x = replicate x.length e := by
  have hx : x.count e ≤ x.length := List.count_le_length
  unfold cost at h
  have he : x.count e = x.length := by omega
  exact List.eq_replicate_of_mem fun b hb => (List.count_eq_length.mp he b hb).symm

def slack (k : ℕ) := k * ((k*k)*(k*k) + (k*k) + (k*k)*(k*k))

def Witness (e : α) (D : ℕ → ℕ → Prop) (m : ℕ) (p : List α) : Prop :=
  cost e p = 0 ∨
  ∃ a x g b, p = replicate a e ++ x ++ replicate g e ++ b ∧
    x.length * x.length ≤ g ∧ m ≤ g*g ∧ D m g

theorem Witness.pad {m : ℕ} {p : List α} (h : Witness e D m p) (k : ℕ) :
    Witness e D m (replicate k e ++ p) := by
  rcases h with h | ⟨a,x,g,b,rfl,hx,hm,hd⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨k+a,x,g,b,by simp only [replicate_add, List.append_assoc],hx,hm,hd⟩

/-- A single infix of one original atom. The outer pieces are charged
only for their non-idle sites. -/
def Reduced (e : α) (A : List α → Prop) (D : ℕ → ℕ → Prop)
    (k M : ℕ) (w : List α) : Prop :=
  k * cost e w ≤ w.length + slack k ∨
  ∃ p v s W, A W ∧ W.length ≤ M ∧ v <:+: W ∧ w = p ++ v ++ s ∧
    k * (cost e p + cost e s) ≤ w.length + slack k ∧ Witness e D W.length p

theorem Reduced.pad {w : List α} {k l m : ℕ} (h : Reduced e A D k l w)
    (hl : l ≤ m) (a b : ℕ) :
    Reduced e A D k m (replicate a e ++ w ++ replicate b e) := by
  rcases h with h | ⟨p,v,s,W,hw,hM,hv,rfl,hc,ht⟩
  · left
    simp only [cost_append, cost_idle, length_append, length_replicate, Nat.zero_add, Nat.add_zero]
    omega
  · right
    refine ⟨replicate a e ++ p,v,s ++ replicate b e,W,hw,hM.trans hl,hv,by simp,?_,ht.pad a⟩
    simp only [cost_append, cost_idle, length_append, length_replicate, Nat.zero_add, Nat.add_zero] at hc ⊢
    omega

theorem Reduced.small {x y : List α} {l r g k : ℕ}
    (hx : x.length ≤ l) (hy : y.length ≤ r)
    (h : Spaced D l r g) (hg : g ≤ k*k) :
    Reduced e A D k (l + g + r) (x ++ replicate g e ++ y) := by
  left
  refine le_trans (b := slack k) ?_ (Nat.le_add_left _ _)
  apply Nat.mul_le_mul_left
  refine (cost_le _ _).trans ?_
  simp only [length_append, length_replicate]
  have h' := h.large.trans (Nat.mul_self_le_mul_self hg)
  omega

theorem Spaced.pay {l r g k : ℕ} (h : Spaced D l r g) (hg : k*k ≤ g) :
    k * min l r ≤ g := by
  rcases Nat.le_total k (min l r) with hs | hs
  · exact (Nat.mul_le_mul_right _ hs).trans h.small
  · exact (Nat.mul_le_mul_left _ hs).trans hg

theorem Reduced.goLeft {x y : List α} {l r g k : ℕ}
    (h : Reduced e A D k l x) (hy : k * y.length ≤ g) :
    Reduced e A D k (l+g+r) (x ++ replicate g e ++ y) := by
  have pay := (Nat.mul_le_mul_left k (cost_le e y)).trans hy
  rcases h with h | ⟨p,v,s,W,hw,hM,hv,rfl,hc,ht⟩
  · left
    simp only [length_append, length_replicate, cost_append, cost_idle, Nat.add_zero,
      Nat.mul_add]
    omega
  · right
    refine ⟨p,v,s ++ replicate g e ++ y,W,hw,by omega,hv,by simp,?_,ht⟩
    simp only [cost_append, cost_idle, length_append, length_replicate,
      Nat.add_zero, Nat.mul_add] at hc ⊢
    omega

theorem Reduced.goRight {x y : List α} {l r g k : ℕ}
    (h : Reduced e A D k r y) (hx : k * x.length ≤ g)
    (hs : x.length * x.length ≤ g) (gap : Spaced D l r g) :
    Reduced e A D k (l+g+r) (x ++ replicate g e ++ y) := by
  have pay := (Nat.mul_le_mul_left k (cost_le e x)).trans hx
  rcases h with h | ⟨p,v,s,W,hw,hM,hv,rfl,hc,_⟩
  · left
    simp only [length_append, length_replicate, cost_append, cost_idle, Nat.add_zero,
      Nat.mul_add]
    omega
  · right
    refine ⟨x ++ replicate g e ++ p,v,s,W,hw,by omega,hv,by simp,?_,?_⟩
    · simp only [cost_append, cost_idle, length_append, length_replicate,
        Nat.add_zero, Nat.mul_add] at hc ⊢
      omega
    · have h' : W.length ≤ max l r := hM.trans (Nat.le_max_right _ _)
      exact Or.inr ⟨0,x,g,p,by simp,hs,h'.trans gap.large,gap.rule _ h'⟩

theorem Window.reduce {w : List α} {M : ℕ} (h : Window e A D M w) (k : ℕ) :
    Reduced e A D k M w := by
  induction h with
  | @atom w v hw hv =>
    right
    exact ⟨[],v,[],w,hw,le_rfl,hv,by simp,by simp [cost],Or.inl (by simp [cost])⟩
  | empty => left; simp
  | widen _ hl a b ih => exact ih.pad hl a b
  | @join l r g x y _ _ xl yr h left right =>
    rcases Nat.le_total g (k*k) with hg | hg
    · exact Reduced.small xl yr h hg
    have hp := h.pay hg
    rcases Nat.le_total r l with hr | hl
    · rw [Nat.min_eq_right hr] at hp
      exact left.goLeft ((Nat.mul_le_mul_left _ yr).trans hp)
    · have hs := h.small
      rw [Nat.min_eq_left hl] at hp hs
      exact right.goRight ((Nat.mul_le_mul_left _ xl).trans hp)
        ((Nat.mul_self_le_mul_self xl).trans hs) h

/-- The estimate is uniform over the tree depth, position and atom lengths. -/
theorem Made.local_reduction {v w : List α} (h : Made e A D w) (hv : v <:+: w)
    (k : ℕ) : Reduced e A D k w.length v :=
  (h.crop hv).reduce k

end RowWindows
