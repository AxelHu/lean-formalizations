module
public import CommutingLifts.LieVerticesGraded
public import Mathlib.LinearAlgebra.AffineSpace.Dimension

/-!
# The empty flat and degree steps at the complements of a point
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module AffineSubspace
namespace Flags.Flat
variable {R V : Type} [Field R] [AddCommGroup V] [Module R V]

scoped instance finite [Finite V] : Fintype (AffineSubspace R V) := by
  let : Finite (AffineSubspace R V) :=
    Finite.of_injective (fun A : AffineSubspace R V => (A : Set V)) SetLike.coe_injective
  exact Fintype.ofFinite _

def level (A : AffineSubspace R V) : ℕ :=
  if A = ⊥ then 0 else finrank R A.direction + 1

theorem empty : level (⊥ : AffineSubspace R V) = 0 := ite_eq_left rfl

theorem formula {A : AffineSubspace R V} {x : V} (hx : x ∈ A) :
    level A = finrank R A.direction + 1 :=
  ite_eq_right ((A.nonempty_iff_ne_bot).mp ⟨x,hx⟩)

theorem whole : level (⊤ : AffineSubspace R V) = finrank R V + 1 := by
  rw [formula (mem_top R V (0 : V)),direction_top]
  simp

theorem point (x : V) : level ({x} : AffineSubspace R V) = 1 := by
  rw [formula (show x ∈ ({x} : AffineSubspace R V) from AffineSubspace.mem_singleton x),direction_singleton]
  simp

variable [FiniteDimensional R V]

theorem increasing : StrictMono (level (R := R) (V := V)) := by
  intro A B h
  obtain ⟨b,hb⟩ := B.nonempty_iff_ne_bot.mpr (ne_bot_of_gt h)
  rw [formula hb]
  rcases A.eq_bot_or_nonempty with ha|⟨a,ha⟩
  · rw [ha,empty]; omega
  rw [formula ha]
  exact Nat.add_lt_add_right (Submodule.finrank_lt_finrank_of_lt
    (direction_lt_of_nonempty h ⟨a,ha⟩)) _

theorem increment {x : V} (A : AffineSubspace R V) (hx : x ∉ A) :
    level A + 1 = level (A ⊔ {x}) := by
  rcases A.eq_bot_or_nonempty with h|⟨a,ha⟩
  · rw [h,bot_sup_eq,empty,point]
  have hs : x ∈ ({x} : AffineSubspace R V) := AffineSubspace.mem_singleton x
  have ne : x -ᵥ a ∉ A.direction := mt (vsub_right_mem_direction_iff_mem ha x).mp hx
  have ho : x ∈ (A ⊔ {x} : AffineSubspace R V) := (le_sup_right : ({x} : AffineSubspace R V) ≤ A ⊔ {x}) hs
  rw [formula ha,formula ho,direction_sup ha hs,direction_singleton,sup_bot_eq,
    Submodule.finrank_sup_span_singleton ne]

theorem steps : Ranked.Steps (level (R := R) (V := V)) := by
  intro A h
  obtain ⟨x,hx⟩ := A.nonempty_iff_ne_bot.mpr h
  have hs : x ∈ ({x} : AffineSubspace R V) := AffineSubspace.mem_singleton x
  refine ⟨{x},?_,?_⟩
  · intro y hy
    rwa [eq_of_mem_singleton hy]
  · intro y
    have ne : x ∉ y.val := by
      intro hh
      have : x ∈ y.val ⊓ ({x} : AffineSubspace R V) := ⟨hh,hs⟩
      rw [y.property.2] at this
      exact notMem_bot R V x this
    exact (increment y.val ne).trans (congrArg level y.property.1)

theorem matching [Finite V] :
    ∃ d : Rule (⊥ : AffineSubspace R V) ⊤, d.Single ((finrank R V : ℤ) + 1) := by
  simpa only [whole,Nat.cast_add,Nat.cast_one] using
    Ranked.match_top level increasing empty steps (⊤ : AffineSubspace R V)

end Flags.Flat

end LieVertices

end
end CommutingLifts
