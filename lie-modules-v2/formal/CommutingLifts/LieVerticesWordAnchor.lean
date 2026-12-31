module
public import CommutingLifts.LieVerticesWordBrackets

/-!
# Straightening at any chosen letter using only Jacobi
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open MonoidAlgebra Dynkin

variable {A B K : Type} [CommRing K]


open Submodule

def anchor (K : Type) [CommRing K] (a : A) (s : List A) : Submodule K (W K A) :=
  span K {u | ∃ x : List A, (a :: x).Perm s ∧ comb K (a :: x) = u}

theorem start (a : A) (v : List A) : comb K (a :: v) ∈ anchor K a (a :: v) :=
  subset_span ⟨v, List.Perm.refl _, rfl⟩

theorem move {a : A} {s t : List A} {u : W K A} (h : u ∈ anchor K a s)
    (hp : s.Perm t) : u ∈ anchor K a t := by
  refine (span_le.mpr ?_ : anchor K a s ≤ anchor K a t) h
  rintro _ ⟨x,hx,rfl⟩
  exact subset_span ⟨x,hx.trans hp,rfl⟩

theorem next {a : A} {s : List A} {u : W K A} (h : u ∈ anchor K a s) (b : A) :
    bracket u (letterWord K [b]) ∈ anchor K a (s ++ [b]) := by
  induction h using span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← comb_concat (by simp)]
    exact subset_span ⟨x ++ [b],hx.append_right _,rfl⟩
  | zero => simp [bracket]
  | add x y _ _ hx hy =>
    rw [show bracket (x+y) (letterWord K [b]) = bracket x (letterWord K [b]) +
        bracket y (letterWord K [b]) by unfold bracket; rw [add_mul, mul_add]; abel]
    exact add_mem hx hy
  | smul r x _ hx =>
    unfold bracket at *
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
    exact smul_mem _ r hx

theorem join {a : A} {s : List A} {u : W K A} (h : u ∈ anchor K a s) (v : List A) :
    bracket u (comb K v) ∈ anchor K a (s ++ v) := by
  induction v using List.reverseRecOn generalizing s u with
  | nil => simp [bracket, comb]
  | append_singleton v b ih =>
    by_cases hv : v = []
    · subst v; exact next h b
    rw [comb_concat hv, jac, ← List.append_assoc]
    apply sub_mem (next (ih h) _)
    apply move (ih (next h b))
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

theorem straighten {a : A} {s : List A} (ha : a ∈ s) :
    comb K s ∈ anchor K a s := by
  induction s using List.reverseRecOn with
  | nil => contradiction
  | append_singleton v b ih =>
    by_cases hv : v = []
    · subst v
      have he : a = b := by simpa using ha
      subst b
      exact start a []
    rw [comb_concat hv]
    rcases List.mem_append.mp ha with hv'|hb
    · exact next (ih hv') b
    have he : a = b := by simpa using hb
    subst b
    rw [skew]
    exact neg_mem (move (join (start a []) v) List.perm_append_comm)

theorem closed (u v : List A) (hu : u ≠ []) :
    bracket (comb K u) (comb K v) ∈ span K (comb K '' {w | w.Perm (u ++ v)}) := by
  obtain ⟨a, x, rfl⟩ := List.exists_cons_of_ne_nil hu
  apply (show anchor K a ((a :: x) ++ v) ≤ _ from ?_) (join (start a x) v)
  refine span_le.mpr ?_
  rintro _ ⟨y, hy, rfl⟩
  exact subset_span ⟨a :: y,hy,rfl⟩

end Word

end LieVertices

end
end CommutingLifts
