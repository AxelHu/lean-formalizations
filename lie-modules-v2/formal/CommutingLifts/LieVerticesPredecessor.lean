module
public import CommutingLifts.LieVerticesStandardClass

/-!
# Reading a word as a sequence of predecessor tests
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags.Partition

variable {X K : Type}

namespace Path

open Equiv

variable [LinearOrder X]

def seek (i : X) : X → List X → X
  | _, [] => i
  | a, b :: l => if i = b then a else seek i b l

def prev : List X → X → X
  | [], i => i
  | a :: l, i => seek i a (a :: l)

theorem seek_map (g : Perm X) (i a : X) (l : List X) :
    seek (g i) (g a) (l.map g) = g (seek i a l) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    by_cases h : i = b <;> simp [seek,g.injective.eq_iff,h,ih]

theorem prev_map (g : Perm X) (l : List X) (i : X) :
    prev (l.map g) (g i) = g (prev l i) := by
  cases l with
  | nil => rfl
  | cons a l => exact seek_map g i a (a :: l)

theorem head (a : X) (l : List X) : prev (a :: l) a = a := by simp [prev,seek]

theorem tail {i a b : X} (ha : i ≠ a) (hb : i ≠ b) (l : List X) :
    prev (a :: b :: l) i = prev (b :: l) i := by
  simp [prev,seek,ha,hb]

theorem seek_snoc {i a : X} (h : i ≠ a) (b : X) (l : List X) :
    seek i b (l ++ [a]) = seek i b l := by
  induction l generalizing b with
  | nil => simp [seek,h]
  | cons c l ih => simp [seek,ih]

theorem prev_snoc {i a : X} (h : i ≠ a) (l : List X) :
    prev (l ++ [a]) i = prev l i := by
  cases l with
  | nil => simp [prev,seek,h]
  | cons b l => exact seek_snoc h b (b :: l)

theorem prior (i a : X) (l r : List X) (h : i ∉ l) :
    seek i a (l ++ i :: r) = (l.getLast?).getD a := by
  induction l generalizing a with
  | nil => simp [seek]
  | cons b l ih =>
    simp only [List.mem_cons,not_or] at h
    obtain ⟨hb,hl⟩ := h
    rw [List.cons_append,seek,ite_eq_right hb,ih _ hl]
    cases l with
    | nil => simp
    | cons c t => simp [List.getLast?_eq_some_getLast (List.cons_ne_nil c t)]

theorem previous (i : X) (l r : List X) (h : i ∉ l) (hl : l ≠ []) :
    prev (l ++ i :: r) i ∈ l := by
  obtain ⟨b,t,rfl⟩ := List.exists_cons_of_ne_nil hl
  change seek i b ((b :: t) ++ i :: r) ∈ _
  rw [prior _ b (b :: t) r h,List.getLast?_eq_some_getLast hl,Option.getD_some]
  exact List.getLast_mem hl

theorem after (a b : X) (l r : List X) (h : b ∉ l ++ [a]) :
    prev (l ++ a :: b :: r) b = a := by
  change prev (l ++ ([a] ++ b :: r)) b = a
  rw [← List.append_assoc]
  have hl : l ++ [a] ≠ [] := by simp
  generalize hq : l ++ [a] = q at *
  obtain ⟨u,v,rfl⟩ := List.exists_cons_of_ne_nil hl
  change seek b u ((u :: v) ++ b :: r) = _
  rw [prior _ u (u :: v) r h,← hq]
  simp

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
