module
public import CommutingLifts.LieVerticesMatrixSpace

/-!
# Multiplication in the image and short witnesses for a two-sided ideal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

open Dynkin Adjacent

abbrev Mix := List (List ℕ × Bool)
abbrev Path := List (Mix × Mix)

variable {α K : Type} [Field K] {d n : ℕ} {o : Ops α} {g : ℕ → α}

def word (o : Ops α) (d n : ℕ) (g : ℕ → α) : List ℕ → α
  | [] => o.one d
  | i::l => if 1 ≤ i ∧ i < n then o.mul d (g i) (word o d n g l) else word o d n g l

def mix (o : Ops α) (d n : ℕ) (g : ℕ → α) : Mix → α
  | [] => o.zero
  | (w,neg)::l =>
    let p := word o d n g w
    o.plus (if neg then o.neg p else p) (mix o d n g l)

def grow (o : Ops α) (d n : ℕ) (g : ℕ → α) (a : α) : Path → α
  | [] => a
  | (l,u)::xs =>
    let b := grow o d n g a xs
    o.plus b (o.mul d (o.mul d (mix o d n g l) b) (mix o d n g u))

variable [DecidableEq α] (r : Realizes K o d) (h : coxeter o d n g = true)

theorem word_mem (w : List ℕ) : r.read (word o d n g w) ∈ Set.range (algebra r h) := by
  induction w with
  | nil => exact ⟨1,by rw [map_one,word,r.one]⟩
  | cons i w ih =>
    obtain ⟨x,hx⟩ := ih
    rw [word]
    split
    next he => exact ⟨monomial K (Adjacent.simple n i) * x, by rw [map_mul, generator r h he.1 he.2,
      r.mul, hx]⟩
    next => exact ⟨x,hx⟩

theorem mix_mem (m : Mix) : r.read (mix o d n g m) ∈ Set.range (algebra r h) := by
  induction m with
  | nil => exact ⟨0,by rw [map_zero,mix,r.zero]⟩
  | cons w m ih =>
    obtain ⟨w,t⟩ := w
    obtain ⟨x,hx⟩ := word_mem r h w
    obtain ⟨y,hy⟩ := ih
    refine ⟨(if t then -x else x)+y, ?_⟩
    cases t <;> simp only [mix, Bool.false_eq_true, ↓reduceIte, map_add, map_neg, hx, hy,
      r.plus, r.neg]

theorem grow_mem (a : GroupRing K n) {b : α} (hb : algebra r h a = r.read b) (p : Path) :
    ∃ x, Wrap a x ∧ algebra r h x = r.read (grow o d n g b p) := by
  induction p with
  | nil => exact ⟨a,.start,hb⟩
  | cons lr p ih =>
    obtain ⟨l,u⟩ := lr
    obtain ⟨v,hv⟩ := mix_mem r h l
    obtain ⟨w,hw⟩ := mix_mem r h u
    obtain ⟨z,hz,he⟩ := ih
    exact ⟨z + v*z*w,.add hz (.sandwich v w hz), by
      rw [grow,map_add,map_mul,map_mul,hv,hw,he,r.plus,r.mul,r.mul]⟩

structure Seed (α : Type) where
  tip : Factors α
  path : Path
  right : α

def Seed.test (s : Seed α) (o : Ops α) (d n : ℕ) (g : ℕ → α) (b : α) : Bool :=
  s.tip.test o d 1 b && decide (o.mul d (grow o d n g b s.path) s.right = o.one d)

theorem Seed.simple (s : Seed α) (a : GroupRing K n) {b : α}
    (hb : algebra r h a = r.read b) (hc : s.test o d n g b = true) :
    IsSimpleModule (GroupRing K n) (Space (algebra r h)) ∧ (algebra r h a).rank = 1 := by
  obtain ⟨ht,hf⟩ := Bool.and_eq_true_iff.mp hc
  have hd : 1 ≤ d := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ht).1).1
  have hr : (algebra r h a).rank = 1 := by rw [hb]; exact s.tip.correct r ht
  obtain ⟨x,hx,he⟩ := grow_mem r h a hb s.path
  have hu := congrArg r.read (of_decide_eq_true hf)
  rw [r.mul,r.one,← he] at hu
  exact ⟨Packed.simple _ hd hx hr hu,hr⟩

end Packed

end LieVertices

end
end CommutingLifts
