module
public import CommutingLifts.LieVerticesRelativeJoinAction

/-!
# Embedding a transverse hyperplane and restricting to it
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable {D : P}

theorem Walk.refine (h : Walk H (D ⊓ H) x a) (hh : H ≤ E) :
    Walk E D x a := by
  induction a generalizing x with
  | nil => trivial
  | cons z a ih =>
    obtain ⟨hs,hb⟩ := walk_cons.mp h
    refine ⟨⟨hs.le,hs.dim_eq,hs.high.trans hh,?_⟩,ih hb⟩
    have he : z ⊓ D ≤ H := inf_le_left.trans hs.high
    rw [← inf_eq_left.mpr he,inf_assoc,hs.good]

theorem Cut.chamber_slice (h : Cut E H) (hd : Side E H D) (ha : Inside H a) :
    Chamber E D a ↔ Chamber H (D ⊓ H) a := by
  have h₁ := h.gap
  have h₂ := h.diff hd
  constructor
  · intro hc
    refine ⟨(hc.walk.restrict (ha.bound bot_le)).avoid ?_,by have := hc.length; omega⟩
    rw [← inf_assoc,hc.walk.end_good (by simp),bot_inf_eq]
  · intro hc
    exact ⟨hc.walk.refine h.le,by have := hc.length; omega⟩

variable {A : Type} [AddCommGroup A] {f : List P → A}

/-- Extend a coefficient row by zero off the distinguished hyperplane.
The same operation extracts the rows of a chain which lie in that hyperplane. -/
def portion (H : P) (f : List P → A) (a : List P) := if Inside H a then f a else 0

omit [OrderBot P] [Geometry P] in
theorem portion_panel (H : P) (f : List P → A) (a b : List P) (t : P) :
    portion H f (a ++ t :: b) =
      if Inside H a ∧ Inside H b then (if t ≤ H then f (a ++ t :: b) else 0) else 0 := by
  simp only [portion,inside_append,inside_cons,← ite_and]
  simp only [and_left_comm,and_comm]

variable [Fintype P]

theorem Cut.embed_cycle (h : Cut E H) (hd : Side E H D) (hf : Cycle H (D ⊓ H) f) :
    Cycle E D (portion H f) := by
  constructor
  · intro a hn
    rw [portion] at hn
    split at hn
    next ha => exact (h.chamber_slice hd ha).mpr (hf.support hn)
    next => contradiction
  · intro a b
    refine Eq.trans ?_ (hf.panel a b)
    apply sum_congr rfl
    intro t _
    rw [portion]
    split
    · rfl
    next ht =>
      by_contra hn
      exact ht (hf.support (Ne.symm hn)).inside

theorem Cut.slice_interior (h : Cut E H) (hd : Side E H D) (hf : Cycle E D f) :
    Interior H (D ⊓ H) (portion H f) := by
  constructor
  · intro a hn
    rw [portion] at hn
    split at hn
    next ha => exact (h.chamber_slice hd ha).mp (hf.support hn)
    next => contradiction
  · intro a v b
    simp_rw [portion_panel]
    split
    next he =>
      refine Eq.trans ?_ (hf.panel a (v :: b))
      apply sum_congr rfl
      intro t _
      split
      · rfl
      next ht =>
        by_contra hn
        have hw := (walk_insert.mp (hf.support (Ne.symm hn)).walk).2.2
        exact ht ((walk_cons.mp hw).1.le.trans (inside_cons.mp he.2).1)
    next => simp

def embed (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (h : Cut E H) (hd : Side E H D) : top R A H (D ⊓ H) →ₗ[R] top R A E D where
  toFun f := ⟨portion H f.val,h.embed_cycle hd (mem_top.mp f.property)⟩
  map_add' f g := by
    apply Subtype.ext
    funext a
    change portion H (f.val + g.val) a = portion H f.val a + portion H g.val a
    simp only [portion,Pi.add_apply]
    split <;> simp
  map_smul' r f := by
    apply Subtype.ext
    funext a
    change portion H (r • f.val) a = r • portion H f.val a
    simp only [portion,Pi.smul_apply]
    split <;> simp

end
end CommutingLifts.LieVertices.Relative
