module
public import CommutingLifts.LieVerticesRelativeRank

/-!
# Saturated words and the top chamber condition
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

variable {P : Type} {a b : List P} {x y : P}

def finish (x : P) (s : List P) := s.foldl (fun _ v => v) x

@[simp] theorem finish_nil (x : P) : finish x [] = x := rfl

@[simp] theorem finish_cons (x y : P) (a : List P) : finish x (y :: a) = finish y a := rfl

theorem finish_append (x : P) (a b : List P) :
    finish x (a ++ b) = finish (finish x a) b := List.foldl_append

@[simp] theorem finish_snoc (x : P) (a : List P) (y : P) : finish x (a ++ [y]) = y := by
  rw [finish_append]; rfl

open Geometry

variable [Lattice P] [OrderBot P] [Geometry P] {E H Y z : P} {c s : List P}

structure Step (E Y x y : P) : Prop where
  le : x ≤ y
  dim_eq : dim y = dim x + 1
  high : y ≤ E
  good : y ⊓ Y = ⊥

def Walk (E Y : P) : P → List P → Prop
  | _, [] => True
  | x, y :: b => Step E Y x y ∧ Walk E Y y b

theorem walk_cons : Walk E Y x (y :: a) ↔ Step E Y x y ∧ Walk E Y y a := Iff.rfl

theorem walk_append (E Y x : P) (a b : List P) :
    Walk E Y x (a ++ b) ↔ Walk E Y x a ∧ Walk E Y (finish x a) b := by
  induction a generalizing x with
  | nil => simp [Walk]
  | cons y a ih => simp only [List.cons_append,walk_cons,ih,finish_cons,and_assoc]

theorem walk_insert :
    Walk E Y x (a ++ y :: b) ↔ Walk E Y x a ∧ Step E Y (finish x a) y ∧ Walk E Y y b := by
  rw [walk_append,walk_cons]

theorem Walk.level (h : Walk E Y x a) : dim (finish x a) = dim x + a.length := by
  induction a generalizing x with
  | nil => simp
  | cons y a ih =>
    obtain ⟨hs,hb⟩ := walk_cons.mp h
    rw [finish_cons,ih hb,hs.dim_eq,List.length_cons]
    omega

theorem Walk.end_le (h : Walk E Y x a) (hx : x ≤ E) : finish x a ≤ E := by
  induction a generalizing x with
  | nil => exact hx
  | cons y a ih =>
    obtain ⟨hs,hb⟩ := walk_cons.mp h
    exact ih hb hs.high

theorem Walk.end_good (h : Walk E Y x a) (hx : x ⊓ Y = ⊥) :
    finish x a ⊓ Y = ⊥ := by
  induction a generalizing x with
  | nil => exact hx
  | cons y a ih =>
    obtain ⟨hs,hb⟩ := walk_cons.mp h
    exact ih hb hs.good

theorem Walk.le_end (h : Walk E Y x a) : x ≤ finish x a := by
  induction a generalizing x with
  | nil => exact le_rfl
  | cons y a ih =>
    obtain ⟨hs,hb⟩ := walk_cons.mp h
    exact hs.le.trans (ih hb)

theorem Walk.bounds (h : Walk E Y x a) (hy : y ∈ a) :
    x ≤ y ∧ y ≤ finish x a := by
  induction a generalizing x with
  | nil => simp at hy
  | cons z a ih =>
    obtain ⟨hs,hb⟩ := walk_cons.mp h
    rcases List.mem_cons.mp hy with rfl | hm
    · exact ⟨hs.le,hb.le_end⟩
    · exact ⟨hs.le.trans (ih hb hm).1,(ih hb hm).2⟩

theorem Walk.restrict (h : Walk E Y x a) (he : finish x a ≤ H) : Walk H Y x a := by
  induction a generalizing x with
  | nil => trivial
  | cons z a ih =>
    obtain ⟨hs,hb⟩ := walk_cons.mp h
    exact ⟨⟨hs.le,hs.dim_eq,hb.le_end.trans he,hs.good⟩,ih hb he⟩

theorem Walk.weaken (h : Walk E Y x a) (he : E ≤ H) : Walk H Y x a := by
  induction a generalizing x with
  | nil => trivial
  | cons z a ih =>
    obtain ⟨hs,hb⟩ := walk_cons.mp h
    exact ⟨⟨hs.le,hs.dim_eq,hs.high.trans he,hs.good⟩,ih hb⟩

theorem Walk.bound (h : Walk E Y ⊥ a) (hy : Y ≤ E) : dim Y + a.length ≤ dim E := by
  have h₁ := dim_le (sup_le (h.end_le bot_le) hy)
  have h₂ := Geometry.modular (finish ⊥ a) Y
  rw [h.level,h.end_good (by simp),Geometry.zero] at h₂
  omega

/-- In the dual order a chamber lists every nonzero step of a saturated
flag inside E and disjoint from Y. The empty chamber is used at E = Y. -/
structure Chamber (E Y : P) (a : List P) : Prop where
  walk : Walk E Y ⊥ a
  length : dim Y + a.length = dim E

theorem Chamber.finish_rank (ha : Chamber E Y a) : dim (finish ⊥ a) = a.length := by
  rw [ha.walk.level,Geometry.zero,zero_add]

theorem Chamber.fills (ha : Chamber E Y a) (hy : Y ≤ E) : finish ⊥ a ⊔ Y = E := by
  apply dim_eq (sup_le (ha.walk.end_le bot_le) hy)
  have h := Geometry.modular (finish ⊥ a) Y
  rw [ha.finish_rank,ha.walk.end_good (by simp),Geometry.zero] at h
  have := ha.length
  omega

theorem Chamber.escapes (ha : Chamber E Y a) (h : Cut E H) (hy : Y ≤ H) :
    ¬ finish ⊥ a ≤ H := by
  intro hlo
  have hh := sup_le hlo hy
  rw [ha.fills (hy.trans h.le)] at hh
  have h₁ := dim_le hh
  have h₂ := h.gap
  omega

end
end CommutingLifts.LieVertices.Relative
