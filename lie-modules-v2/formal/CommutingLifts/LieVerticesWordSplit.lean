module
public import CommutingLifts.LieVerticesWordAnchor

/-!
# Spanning by two combs rooted at prescribed letters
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

def fork (K : Type) [CommRing K] (a b : A) (x y : List A) : W K A :=
  bracket (comb K (a :: x)) (comb K (b :: y))

def pairsSpan (K : Type) [CommRing K] (a b : A) (s : List A) : Submodule K (W K A) :=
  span K {u | ∃ x y : List A, ((a :: x) ++ (b :: y)).Perm s ∧ fork K a b x y = u}

theorem pairs_move {a b : A} {s t : List A} {u : W K A} (h : u ∈ pairsSpan K a b s)
    (hp : s.Perm t) : u ∈ pairsSpan K a b t := by
  refine (span_le.mpr ?_ : pairsSpan K a b s ≤ pairsSpan K a b t) h
  rintro _ ⟨x,y,hx,rfl⟩
  exact subset_span ⟨x,y,hx.trans hp,rfl⟩

theorem fork_next (a b c : A) (x y : List A) :
    bracket (fork K a b x y) (letterWord K [c]) =
      fork K a b (x ++ [c]) y + fork K a b x (y ++ [c]) := by
  unfold fork
  rw [show a :: (x ++ [c]) = (a :: x) ++ [c] from rfl,
    show b :: (y ++ [c]) = (b :: y) ++ [c] from rfl, comb_concat (by simp),
    comb_concat (x := b :: y) (by simp),jac]
  abel

theorem pairs_next {a b : A} {s : List A} {u : W K A} (h : u ∈ pairsSpan K a b s)
    (c : A) : bracket u (letterWord K [c]) ∈ pairsSpan K a b (s ++ [c]) := by
  induction h using span_induction with
  | mem y hy =>
    obtain ⟨x,y,hxy,rfl⟩ := hy
    rw [fork_next]
    apply add_mem
    · refine subset_span ⟨x ++ [c],y,?_,rfl⟩
      apply List.Perm.trans _ (hxy.append_right [c])
      change (((a :: x) ++ [c]) ++ (b :: y)).Perm _
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    · refine subset_span ⟨x,y ++ [c],?_,rfl⟩
      have p := hxy.append_right [c]
      rw [List.append_assoc] at p
      exact p
  | zero => simp [bracket]
  | add x y _ _ hx hy =>
    rw [show bracket (x+y) (letterWord K [c]) = bracket x (letterWord K [c]) +
        bracket y (letterWord K [c]) by unfold bracket; rw [add_mul, mul_add]; abel]
    exact add_mem hx hy
  | smul r x _ hx =>
    unfold bracket at *
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
    exact smul_mem _ r hx

theorem anchored_pairs {a b : A} {x : List A} (hb : b ∈ x) :
    comb K (a :: x) ∈ pairsSpan K a b (a :: x) := by
  induction x using List.reverseRecOn with
  | nil => contradiction
  | append_singleton x c ih =>
    change comb K ((a :: x) ++ [c]) ∈ pairsSpan K a b ((a :: x) ++ [c])
    rw [comb_concat (by simp)]
    rcases List.mem_append.mp hb with h|h
    · exact pairs_next (ih h) _
    have he : b = c := by simpa using h
    subst c
    exact subset_span ⟨x,[],List.Perm.refl _,rfl⟩

theorem split {a b : A} {s : List A} (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) :
    comb K s ∈ pairsSpan K a b s := by
  refine (span_le.mpr ?_ : anchor K a s ≤ pairsSpan K a b s) (straighten ha)
  rintro _ ⟨x,hx,rfl⟩
  have h : b ∈ x := (List.mem_cons.mp (hx.mem_iff.mpr hb)).resolve_left (Ne.symm hab)
  exact pairs_move (anchored_pairs h) hx

end Word

end LieVertices

end
end CommutingLifts
