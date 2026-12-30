module
public import CommutingLifts.LieProportionsTree
public import CommutingLifts.LieProportionsPlace

/-!
# Triangularity in a free family, with the identity on every ordered slot
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Necklaces.Tree

open Submodule

variable {α C K : Type} [LinearOrder α] [Ring C] [Field K] [Algebra K C]
  {B : α → Type}

abbrev Tags (B : α → Type) := Σ i, B i

def expression (z : Tags B → C) (w : List (Tags B)) : C := (w.map z).prod

omit [LinearOrder α] in
theorem expression_mul (z : Tags B → C) (x y : List (Tags B)) :
    expression z x * expression z y = expression z (x ++ y) := by
  rw [expression, expression, expression, List.map_append, List.prod_append]

def brackets (z : Tags B → C) (t : Tree α) : Assign B t → C :=
  match t with
  | leaf i => fun j => z ⟨i,j⟩
  | node s t => fun p =>
    brackets z s p.1 * brackets z t p.2 - brackets z t p.2 * brackets z s p.1

def words (K : Type) [Field K] [Algebra K C] (z : Tags B → C)
    (P : List α → Prop) : Submodule K C :=
  span K (expression z '' {x | P (x.map Sigma.fst)})

def bound (w : List α) (x : List α) := w.length = x.length ∧ w ≤ x
def above (w : List α) (x : List α) := w.length = x.length ∧ w < x

variable {z : Tags B → C}

omit [LinearOrder α] in
theorem word_product {P Q R : List α → Prop}
    (h : ∀ i j, P i → Q j → R (i ++ j))
    {a b : C} (ha : a ∈ words K z P) (hb : b ∈ words K z Q) :
    a * b ∈ words K z R := by
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem a b ha hb =>
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,rfl⟩ := hb
    rw [expression_mul]
    exact subset_span ⟨x ++ y, by rw [Set.mem_ofPred_eq, List.map_append]; exact h _ _ hx hy, rfl⟩
  | zero_left => rw [zero_mul]; exact zero_mem _
  | zero_right => rw [mul_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul_left _ _ _ _ _ h₁ => rw [Algebra.smul_mul_assoc]; exact smul_mem _ _ h₁
  | smul_right _ _ _ _ _ h₁ => rw [Algebra.mul_smul_comm]; exact smul_mem _ _ h₁

theorem head_bound (K : Type) [Field K] [Algebra K C]
    (z : Tags B → C) (t : Tree α) (x : Assign B t) :
    expression z (spell t x) ∈ words K z (bound t.word) :=
  subset_span ⟨spell t x, by rw [Set.mem_ofPred_eq, spell_word]; exact ⟨rfl, le_rfl⟩,rfl⟩

theorem weaker {w : List α} : words K z (above w) ≤ words K z (bound w) := by
  refine span_mono ?_
  rintro x ⟨y,hy,rfl⟩
  exact ⟨y,⟨hy.1,hy.2.le⟩,rfl⟩

theorem append_bound {u v x y : List α} (hx : bound u x) (hy : bound v y) :
    bound (u ++ v) (x ++ y) := by
  refine ⟨by rw [List.length_append,List.length_append,hx.1,hy.1], ?_⟩
  rcases hx.2.eq_or_lt with rfl | h
  · exact hy.2.eq_or_lt.elim (fun e => by rw [e]) (fun h => ((cancel _).mpr h).le)
  · exact (compare_heads h hx.1 _ _).le

theorem leading (K : Type) [Field K] [Algebra K C] (z : Tags B → C)
    (t : Tree α) (h : t.Good) (x : Assign B t) :
    brackets z t x - expression z (spell t x) ∈ words K z (above t.word) := by
  induction t with
  | leaf i =>
    simp only [brackets, expression, spell, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, sub_self]
    exact zero_mem _
  | node s t hs ht =>
    obtain ⟨gs,gt,hst⟩ := h
    have eu := head_bound K z s x.1
    have ev := head_bound K z t x.2
    have hu := hs gs x.1
    have hv := ht gt x.2
    have hu' := (sub_mem_iff_left _ eu).mp (weaker hu)
    have hv' := (sub_mem_iff_left _ ev).mp (weaker hv)
    let W := words K z (above (s.word ++ t.word))
    have h₁ : (brackets z s x.1 - expression z (spell s x.1)) * brackets z t x.2 ∈ W := by
      refine word_product ?_ hu hv'
      intro a b ha hb
      exact ⟨by rw [List.length_append,List.length_append,ha.1,hb.1],compare_heads ha.2 ha.1 _ _⟩
    have h₂ : expression z (spell s x.1) *
        (brackets z t x.2 - expression z (spell t x.2)) ∈ W := by
      refine word_product ?_ eu hv
      intro a b ha hb
      refine ⟨by rw [List.length_append,List.length_append,ha.1,hb.1],?_⟩
      rcases ha.2.eq_or_lt with e | l
      · rw [e]; exact (cancel _).mpr hb.2
      · exact compare_heads l ha.1 _ _
    have h₃ : brackets z t x.2 * brackets z s x.1 ∈ W := by
      refine word_product ?_ hv' hu'
      intro a b ha hb
      exact ⟨by rw [List.length_append,List.length_append,ha.1,hb.1,Nat.add_comm],
        hst.trans_le (append_bound ha hb).2⟩
    rw [brackets, spell, ← expression_mul, word]
    have htotal := W.sub_mem (W.add_mem h₁ h₂) h₃
    rw [sub_mul, mul_sub, sub_add_sub_cancel, sub_right_comm] at htotal
    exact htotal

end Necklaces.Tree

end LieProportions

end
end CommutingLifts
