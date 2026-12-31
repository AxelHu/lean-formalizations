module
public import CommutingLifts.LieVerticesRelativePaths

/-!
# Projection and extension of flags after they leave a hyperplane
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

def project (H : P) (a : List P) := a.map (· ⊓ H)

def raiseBy (r : P) (a : List P) := a.map (r ⊔ ·)

def splice (a : List P) (r : P) (b : List P) := a ++ r :: raiseBy r b

theorem Cut.project_walk (h : Cut E H) (hy : Y ≤ H) (hx : Side E H x)
    (ha : Walk E Y x a) : Walk H Y (x ⊓ H) (project H a) := by
  induction a generalizing x with
  | nil => trivial
  | cons z a ih =>
    obtain ⟨hs,hb⟩ := walk_cons.mp ha
    have hz := hx.up hs.le hs.high
    refine ⟨⟨inf_le_inf_right _ hs.le,?_,inf_le_right,?_⟩,ih hz hb⟩
    · change dim (z ⊓ H) = dim (x ⊓ H) + 1
      have h₁ := h.diff hx
      have h₂ := h.diff hz
      have h₃ := hs.dim_eq
      omega
    · rw [intersect_side _ hy,hs.good]

theorem Cut.raise_walk (h : Cut E H) (hy : Y ≤ H) (hx : Side E H x)
    (hu : x ⊓ H ≤ u) (hH : u ≤ H) (ha : Walk H Y u a) :
    Walk E Y (x ⊔ u) (raiseBy x a) := by
  induction a generalizing u with
  | nil => trivial
  | cons z a ih =>
    obtain ⟨hs,hb⟩ := walk_cons.mp ha
    have hz := h.lift hx (hu.trans hs.le) hs.high
    refine ⟨⟨sup_le_sup_left hs.le x,?_,hz.1.1,?_⟩,ih (hu.trans hs.le) hs.high hb⟩
    · rw [h.rise_dim hz,h.rise_dim (h.lift hx hu hH),hs.dim_eq]
    · rw [← intersect_side _ hy,hz.2,hs.good]

theorem map_fixed {A : Type} {l : List A} {f : A → A} (h : ∀ z ∈ l, f z = z) :
    l.map f = l := by
  suffices l.map f = l.map id by simpa using this
  exact List.map_congr_left h

theorem Cut.raise_project (h : Cut E H) (hx : Side E H x)
    (ha : Walk E Y x a) : raiseBy x (project H a) = a := by
  rw [raiseBy,project,List.map_map]
  apply map_fixed
  intro z hz
  exact h.recover hx (ha.bounds hz).1 ((ha.bounds hz).2.trans (ha.end_le hx.1))

theorem Cut.project_raise (h : Cut E H) (hx : Side E H x)
    (hu : x ⊓ H ≤ u) (hH : u ≤ H) (ha : Walk H Y u a) :
    project H (raiseBy x a) = a := by
  rw [raiseBy,project,List.map_map]
  apply map_fixed
  intro z hz
  exact (h.lift hx (hu.trans (ha.bounds hz).1)
    ((ha.bounds hz).2.trans (ha.end_le hH))).2

theorem Cut.lift_chamber (h : Cut E H) (hy : Y ≤ H) (hr : Rise E H (finish ⊥ a) x)
    (hg : Chamber H Y (a ++ b)) : Chamber E Y (splice a x b) := by
  obtain ⟨ha,hb⟩ := (walk_append _ _ _ _ _).mp hg.walk
  constructor
  · refine walk_insert.mpr ⟨ha.weaken h.le,⟨hr.2.ge.trans inf_le_left,h.rise_dim hr,hr.1.1,?_⟩,?_⟩
    · rw [← intersect_side _ hy,hr.2,ha.end_good (by simp)]
    · have ht := h.raise_walk hy hr.1 hr.2.le (ha.end_le bot_le) hb
      rwa [sup_eq_left.mpr (hr.2.ge.trans inf_le_left)] at ht
  · have hh := hg.length
    simp only [Relative.splice,raiseBy,List.length_append,List.length_cons,List.length_map] at hh ⊢
    have he := h.gap
    omega

theorem Cut.split (h : Cut E H) (hy : Y ≤ H) (ha : finish ⊥ a ≤ H)
    (hx : ¬x ≤ H) (hg : Chamber E Y (a ++ x :: b)) :
    Rise E H (finish ⊥ a) x ∧ Chamber H Y (a ++ project H b) ∧
      raiseBy x (project H b) = b := by
  obtain ⟨hw,hs,hb⟩ := walk_insert.mp hg.walk
  have hu : Side E H x := ⟨hs.high,hx⟩
  have he := h.intersect hu ha hs.le hs.dim_eq
  refine ⟨⟨hu,he⟩,⟨(walk_append _ _ _ _ _).mpr ⟨hw.restrict ha,?_⟩,?_⟩,h.raise_project hu hb⟩
  · rw [← he]
    exact h.project_walk hy hu hb
  · have hh := hg.length
    simp only [project,List.length_append,List.length_cons,List.length_map] at hh ⊢
    have he' := h.gap
    omega

end
end CommutingLifts.LieVertices.Relative
