module
public import CommutingLifts.LieProportionsRealized

/-!
# Reading the two columns with the same coefficients on every assignment
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Necklaces.Tree

open Place Submodule MonoidAlgebra

variable {K A C : Type} [Field K] [Ring C] [Algebra K C] {n : ℕ}
    {B : Fin n → Type}

def paired (K : Type) [Field K] [Algebra K C] (z : Tags B → C)
    (t : Tree (Fin n)) : Submodule K (C × C) :=
  span K (Set.range (fun x : Assign B t => (expression z (spell t x), brackets z t x)))

def join (x y : C × C) : C × C := (x.1 * y.1, x.2 * y.2 - y.2 * x.2)

theorem pair_join {z : Tags B → C} {s t : Tree (Fin n)} {x y : C × C}
    (hx : x ∈ paired K z s) (hy : y ∈ paired K z t) :
    join x y ∈ paired K z (node s t) := by
  induction hx,hy using span_induction₂ with
  | mem_mem a b ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    apply subset_span
    refine ⟨(x,y),?_⟩
    change (expression z (spell s x ++ spell t y), _) = _
    rw [← expression_mul]
    rfl
  | zero_left y _ => simp [join]; exact zero_mem _
  | zero_right x _ => simp [join]; exact zero_mem _
  | add_left u v w _ _ _ hu hv =>
    have he : join (u+v) w = join u w + join v w := by
      simp only [join, Prod.fst_add, Prod.snd_add,add_mul,mul_add,Prod.mk_add_mk]
      congr 1
      abel
    rw [he]
    exact add_mem hu hv
  | add_right u v w _ _ _ hv hw =>
    have he : join u (v+w) = join u v + join u w := by
      simp only [join, Prod.fst_add, Prod.snd_add,add_mul,mul_add,Prod.mk_add_mk]
      congr 1
      abel
    rw [he]
    exact add_mem hv hw
  | smul_left r u v _ _ hu =>
    have he : join (r • u) v = r • join u v := by
      simp [join,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_sub]
    rw [he]
    exact smul_mem _ _ hu
  | smul_right r u v _ _ hv =>
    have he : join u (r • v) = r • join u v := by
      simp [join,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_sub]
    rw [he]
    exact smul_mem _ _ hv

variable {a : Generating K n} {z : Tags B → Words K A}

theorem pair_leaf (h : Spans a z) (i : Fin n) (w : Fin (i.val+1) → A) :
    (put w (a i), put w (a i)) ∈ paired K z (leaf i) := by
  have hw := word_in_space (a i) w
  rw [← h i] at hw
  suffices h' : ∀ y ∈ span K (Set.range (fun j => z ⟨i,j⟩)),
      (y,y) ∈ paired K z (leaf i) from h' _ hw
  intro y hy
  induction hy using span_induction with
  | mem _ hx =>
    obtain ⟨j,rfl⟩ := hx
    refine subset_span ⟨j,?_⟩
    simp only [spell, expression, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one,brackets]
  | zero => exact zero_mem _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | smul _ _ _ hu => exact smul_mem _ _ hu

theorem pair_member (h : Spans a z) (t : Tree (Fin n)) (w : Fin t.deg → A) :
    (put w (raw a t), put w (br a t)) ∈ paired K z t := by
  induction t with
  | leaf i => exact pair_leaf h i w
  | node s t hs ht =>
    let u := fun i : Fin s.deg => w (Fin.castAdd t.deg i)
    let v := fun i : Fin t.deg => w (Fin.natAdd s.deg i)
    have he : w = Fin.append u v := (Fin.append_castAdd_natAdd (f := w)).symm
    change (put w (splice (raw a s) (raw a t)), put w (alt (br a s) (br a t))) ∈ _
    rw [he]
    change (put (Fin.append u v) (splice (raw a s) (raw a t)),
      put (Fin.append u v) (alt (br a s) (br a t))) ∈ paired K z (node s t)
    rw [put_splice, put_alt]
    exact pair_join (hs u) (ht v)

theorem pair_cast (h : Spans a z) (t : Tree (Fin n)) {k : ℕ} (e : t.deg = k)
    (w : Fin k → A) :
    (put w (castOp (raw a) t e), put w (castOp (br a) t e)) ∈ paired K z t := by
  subst k
  exact pair_member h t w

theorem paired_column (h : Spans a z) (c : Neck n) (w : Fin n → A)
    (r : Regular K n) :
    (put w (r * plainColumn a c), put w (r * lieColumn a c)) ∈ paired K z (canonical c) := by
  induction r using MonoidAlgebra.induction_on with
  | of g => rw [put_times,put_times]; exact pair_cast h _ (deg_canon c) _
  | add u v hu hv =>
    rw [add_mul,add_mul,map_add,map_add]
    exact add_mem hu hv
  | smul b u hu =>
    rw [Algebra.smul_mul_assoc,Algebra.smul_mul_assoc,map_smul,map_smul]
    exact smul_mem _ _ hu

end Necklaces.Tree

end LieProportions

end
end CommutingLifts
