module
public import CommutingLifts.LieVerticesRelativeInterior

/-!
# Canonical reading on each block of two successive relative flags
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

theorem Walk.avoid (h : Walk E Y x a) (he : finish x a ⊓ D = ⊥) : Walk E D x a := by
  induction a generalizing x with
  | nil => trivial
  | cons z a ih =>
    obtain ⟨hs,hb⟩ := walk_cons.mp h
    refine ⟨⟨hs.le,hs.dim_eq,hs.high,?_⟩,ih hb he⟩
    exact le_bot_iff.mp ((inf_le_inf_right D hb.le_end).trans he.le)

omit [Geometry P] in
theorem finish_raise (x : P) (a : List P) :
    finish x (raiseBy x a) = x ⊔ finish ⊥ a := by
  have aux (y : P) : finish (x ⊔ y) (raiseBy x a) = x ⊔ finish y a := by
    induction a generalizing y with
    | nil => rfl
    | cons z a ih => exact ih z
  simpa using aux ⊥

omit [Geometry P] in
theorem raise_combine (x : P) (a b : List P) :
    (x :: raiseBy x a) ++ raiseBy (finish ⊥ (x :: raiseBy x a)) b =
      x :: raiseBy x (a ++ raiseBy (finish ⊥ a) b) := by
  rw [finish_cons,finish_raise]
  simp only [raiseBy,List.map_append,List.map_map,List.cons_append,Function.comp_def,sup_assoc]

variable {A : Type} [AddCommGroup A]

/-- Read a flag transverse to D, then continue in D. -/
def paired (E D : P) (f : List P → A) (b a : List P) :=
  if Chamber E D a then f (a ++ raiseBy (finish ⊥ a) b) else 0

variable [Fintype P] {f : List P → A}

theorem paired_interior (hf : Cycle E Y f) (D : P) (b : List P) :
    Interior E D (paired E D f b) := by
  constructor
  · intro a hn
    by_contra he
    exact hn (ite_eq_right he)
  · intro a v c
    by_cases ha : ∃ x, Chamber E D (a ++ x :: v :: c)
    · obtain ⟨u,hu⟩ := ha
      refine Eq.trans ?_ (hf.panel a (v :: (c ++ raiseBy (finish v c) b)))
      apply sum_congr rfl
      intro x _
      rw [paired,finish_append,finish_cons,finish_cons,List.append_assoc,
        List.cons_append,List.cons_append]
      split
      · rfl
      next hn =>
        by_contra hx
        have hw := (hf.support (Ne.symm hx)).walk
        rw [← List.cons_append,← List.cons_append,← List.append_assoc] at hw
        apply hn
        constructor
        · apply ((walk_append _ _ _ _ _).mp hw).1.avoid
          have he := hu.walk.end_good (by simp)
          simpa only [finish_append,finish_cons] using he
        · simpa using hu.length
    · push Not at ha
      simp [paired,ha]

theorem evaluate_cycle {R : Type} [CommRing R] [Module R A]
    (g : top R (top R A D Y) E D) (b : List P) :
    Cycle E D (fun a => (g.val a).val b) := by
  have hg := mem_top.mp g.property
  constructor
  · intro a hn
    apply hg.support
    intro h
    exact hn (by change (g.val a).val b = 0; rw [h]; rfl)
  · intro a c
    have hh : (∑ x : P, (g.val (a ++ x :: c)).val : List P → A) = 0 := by
      rw [← Submodule.coe_sum,hg.panel]
      rfl
    rw [← Finset.sum_apply,hh]
    rfl

end
end CommutingLifts.LieVertices.Relative
