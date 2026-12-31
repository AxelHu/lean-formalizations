module
public import CommutingLifts.LieVerticesCounting

/-!
# The Möbius sum reads the degree of the signed tensor word
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation

namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

open Flags.Flat Flags.Flat.Shift

variable [Fintype G] {p : ℕ} [Fact p.Prime] (e : Source.Elementary G p)

def factors (p : ℕ) (G : Type) [Group G] [Fintype G] :=
  Counting.proper p G (⊥ : Subgroup G) ⊤

def exponent (p : ℕ) (Q : Subgroup G) := Counting.beta p (height p G - height p Q)

def degree (p : ℕ) (S : Finset (Subgroup G)) (V : Subgroup G) :=
  ∑ Q ∈ S, exponent p Q * (if V ≤ Q then 1 else 0)

omit [Fact p.Prime] in
include e in
theorem factor_iff {Q : Subgroup G} : Q ∈ factors p G ↔ Q < ⊤ := by
  rw [factors,Counting.mem_proper (Counting.supported_regular e),and_iff_right bot_le]

include e in
theorem all_degrees (V : Subgroup G) :
    degree p (factors p G) V = (height p G : ℤ) - height p V := by
  have hs := Counting.supported_regular e
  have ht : (factors p G).filter (fun Q => V ≤ Q) = Counting.proper p G V ⊤ := by
    ext Q
    rw [mem_filter,factor_iff e,Counting.mem_proper hs,and_comm]
  have h := Counting.mobius hs (le_top : V ≤ ⊤)
  have hv := Counting.height_le hs (le_top : V ≤ ⊤)
  rw [Counting.top_level] at h hv
  rw [Nat.cast_sub hv] at h
  unfold degree
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,ht]
  exact h

end Dade

end LieVertices

end
end CommutingLifts
