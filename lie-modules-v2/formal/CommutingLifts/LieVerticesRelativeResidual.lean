module
public import CommutingLifts.LieVerticesRelativeShortRead

/-!
# The remaining truncated cycles are supported on the cutting hyperplane
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {A : Type} [AddCommGroup A] {f g : List P → A}

open Translations


def VanishFront (E H : P) (f : List P → A) :=
  ∀ ⦃x a⦄, Point E H x → Inside H a → f (x :: raiseBy x a) = 0

theorem Cut.short_vanish (h : Cut E H) (hf : ShortCycle E Y f) (hz : VanishFront E H f)
    (ha : Inside H a) (hx : ¬ x ≤ H) : f (a ++ x :: b) = 0 := by
  induction a using List.reverseRecOn generalizing x b with
  | nil =>
    change f (x :: b) = 0
    by_contra hn
    obtain ⟨hs,hw⟩ := walk_cons.mp (hf.support hn).walk
    have hp : Point E H x := ⟨⟨hs.high,hx⟩,by rw [hs.dim_eq,Geometry.zero]⟩
    have hi : Inside H (project H b) := fun z h' => ((h.project_window hp.1 le_rfl hw hs.high).1 z h').2
    have he := hz hp hi
    rw [h.raise_project hp.1 hw] at he
    exact hn he
  | append_singleton a v ih =>
    rw [List.append_assoc,List.singleton_append]
    by_contra hn
    obtain ⟨hi,hv⟩ := inside_append.mp ha
    obtain ⟨_,_,hw⟩ := walk_insert.mp (hf.support hn).walk
    have hs := (walk_cons.mp hw).1
    have hside : Side E H x := ⟨hs.high,hx⟩
    have he := h.intersect hside (hv v (by simp)) hs.le hs.dim_eq
    have hu (t : P) (_ : t ∈ univ) (ht : t ≠ v) : f (a ++ t :: x :: b) = 0 := by
      by_cases hl : t ≤ H
      · by_contra hc
        have hs' := (walk_cons.mp (walk_insert.mp (hf.support hc).walk).2.2).1
        exact ht ((h.intersect hside hl hs'.le hs'.dim_eq).symm.trans he)
      · exact ih hi hl
    have hz' := hf.panel a (x::b)
    rw [sum_eq_single v hu (by simp)] at hz'
    exact hn hz'

theorem Cut.short_residual (h : Cut E H) (hf : ShortCycle E Y f) (hz : VanishFront E H f) :
    Cycle H Y f := by
  refine ⟨?_,hf.panel⟩
  intro a hn
  have hc := hf.support hn
  have hi : Inside H a := by
    by_contra hh
    obtain ⟨s,x,b,rfl,hs,hx⟩ := first_outside hh
    exact hn (h.short_vanish hf hz hs hx)
  exact ⟨hc.walk.restrict (hi.bound bot_le),by have := hc.length; have := h.gap; omega⟩

theorem Cut.residual_eq (h : Cut E H) (hf : ShortCycle E Y f) (hg : ShortCycle E Y g)
    (hz : VanishFront E H f) (hw : VanishFront E H g)
    (he : ∀ a, Inside H a → f a = g a) : f = g := by
  funext a
  by_cases hi : Inside H a
  · exact he _ hi
  obtain ⟨s,x,b,rfl,hs,hx⟩ := first_outside hi
  rw [h.short_vanish hf hz hs hx,h.short_vanish hg hw hs hx]

end
end CommutingLifts.LieVertices.Relative
