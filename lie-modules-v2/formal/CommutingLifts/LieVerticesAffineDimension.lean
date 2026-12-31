module
public import CommutingLifts.LieVerticesHyperplaneCount
public import CommutingLifts.LieVerticesAffineModule

/-!
# Count the critical affine flags and the dimension of the source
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

open scoped Flags.Complement

def size (p a : ℕ) := ∏ j ∈ Finset.range a, (p^(j+1)-1)

variable [Finite V] [Fintype R]

theorem counted {A : AffineSubspace R V} (n : ℕ) (eq : level A = n+1) :
    ∃ d : Rule ⊥ A, d.Single ((n : ℤ)+1) ∧
      Fintype.card d.cells = size (Fintype.card R) n := by
  induction n generalizing A with
  | zero =>
    have h := Ranked.short level increasing (show level (⊥ : AffineSubspace R V) + 1 = level A
      by rw [empty,eq])
    refine ⟨h.rule,?_,?_⟩
    · rw [Nat.cast_zero,zero_add]
      exact h.one (fun e => by rw [← e,empty] at eq; omega)
    · rw [h.count bot_le]
      simp [size]
  | succ n ih =>
    have hn : A ≠ ⊥ := by intro e; rw [e,empty] at eq; omega
    obtain ⟨x,hx⟩ := A.nonempty_iff_ne_bot.mpr hn
    have le : ({x} : AffineSubspace R V) ≤ A := fun y h => by rwa [eq_of_mem_singleton h]
    let s := Hyperplane.less (x := x) (A := A)
    let anti := Ranked.anti level increasing s
    let B := fun y => (Ranked.short level increasing (s y)).rule
    have ht (y : Complement ⊥ ({x} : AffineSubspace R V) A) :
        level y.val = n + 1 := by have := s y; omega
    choose U hu hc using fun y => ih (ht y)
    refine ⟨Complement.glue bot_le le anti U B,?_,?_⟩
    · apply Complement.concentration bot_le le anti U B (fun _ => (n : ℤ)+1) hu
      intro y
      rw [show ((n.succ : ℤ) + 1) - (n+1 : ℤ) = 1 by omega]
      exact (Ranked.short level increasing (s y)).one
        (fun e => by have hy := s y; rw [e] at hy; omega)
    · have dim : finrank R A.direction = n+1 := Nat.succ.inj ((formula hx).symm.trans eq)
      rw [Complement.count bot_le le anti U B hc
        (fun y => (Ranked.short level increasing (s y)).count (le_sup_left.trans_eq y.property.1)),
        Hyperplane.count hx (by omega),dim,mul_one,mul_comm]
      exact (Finset.prod_range_succ (fun i => Fintype.card R ^ (i+1) - 1) n).symm

theorem dimension (K : Type) [Field K] :
    finrank K (Shift.coflags R V K) = size (Fintype.card R) (finrank R V) := by
  obtain ⟨r,h,c⟩ := counted (A := (⊤ : AffineSubspace R V)) _ whole
  exact (r.coordinates K h).finrank_eq.trans ((finrank_pi _).trans c)

end Flags.Flat

end LieVertices

end
end CommutingLifts
