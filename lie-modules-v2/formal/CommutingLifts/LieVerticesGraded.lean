module
public import CommutingLifts.LieVerticesShortInterval

/-!
# A complement step criterion for top-degree cohomology
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential
namespace Flags
namespace Ranked

variable {D : Type} [Lattice D] [OrderBot D] (r : D → ℕ)

def Steps := ∀ x : D, x ≠ ⊥ →
  ∃ z, z ≤ x ∧ ∀ y : Complement ⊥ z x, r y.val + 1 = r x

variable (strict : StrictMono r)

omit [OrderBot D] in
include strict in
theorem short {x y : D} (h : r y + 1 = r x) : Short y x := by
  intro t hy hx
  by_cases a : t = y
  · exact Or.inl a
  by_cases b : t = x
  · exact Or.inr b
  have := strict (lt_of_le_of_ne hy (Ne.symm a))
  have := strict (lt_of_le_of_ne hx b)
  omega

include strict in
theorem anti {x z : D} (s : ∀ y : Complement ⊥ z x, r y.val + 1 = r x)
    (y t : Complement ⊥ z x) (h : y.val ≤ t.val) : y = t := by
  apply Subtype.ext
  by_contra ne
  have := strict (lt_of_le_of_ne h ne)
  have := s y
  have := s t
  omega

variable [Fintype D]

include strict in
theorem match_top (zero : r ⊥ = 0) (s : Steps r) (x : D) :
    ∃ d : Rule ⊥ x, d.Single (r x) := by
  suffices ∀ n : ℕ, ∀ x : D, r x ≤ n → ∃ d : Rule ⊥ x, d.Single (r x) from
    this (r x) x le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    by_cases he : x = ⊥
    · subst x
      rw [zero,Nat.cast_zero]
      exact ⟨_,Short.zero _⟩
    obtain ⟨z,hz,f⟩ := s x he
    have small : ∀ y : Complement ⊥ z x, ∃ d : Rule ⊥ y.val, d.Single (r y.val) := by
      intro y
      apply ih (r y.val) _ y.val le_rfl
      have := f y
      omega
    choose A hA using small
    let B := fun y => (short r strict (f y)).rule
    refine ⟨Complement.glue bot_le hz (anti r strict f) A B,?_⟩
    apply Complement.concentration bot_le hz (anti r strict f) A B
      (fun y => r y.val) hA
    intro y
    have rh := f y
    rw [show (r x : ℤ) - r y.val = 1 by omega]
    exact (short r strict rh).one (fun eq => by rw [eq] at rh; omega)

end Ranked
end Flags

end LieVertices

end
end CommutingLifts
