module
public import CommutingLifts.LieVerticesMarksInduction
public import CommutingLifts.LieVerticesAllRanks

/-!
# The regular-basis lower bound saturates the critical-cell upper bound
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Dynkin
open Flags Flags.Symmetry Flags.Partition Flags.Partition.Normal Small.Bounds
open scoped Flags.Partition

namespace Marks

theorem stair_eq (p j : ℕ) : stair p j = p^(j.choose 2) := by
  induction j with
  | zero => simp [stair]
  | succ j ih => rw [stair,ih,Nat.choose_succ_succ,Nat.choose_one_right,pow_add]

variable {n p : ℕ} {P : Subgroup (Sn n)} [hp : Fact p.Prime]
    (grp : IsPGroup p P) (s : Supported P (Letter n) p)
    (K : Type) [Field K] [CharP K p]

include s in
theorem sharp (hn : 1 ≤ n) {a : ℕ} (ha : Nat.card P = p^a) :
    finrank K (localRep K grp).asModule = Nat.card P ^ (Nat.card (Index P (Letter n)) - 1) *
        ((Nat.card (Index P (Letter n)) - 1).factorial * stair p a) := by
  apply le_antisymm (local_bound grp K hn s ha)
  let S := Classical.arbitrary (Sylow p (MulAut P))
  let : Fintype (Weyl P) := Fintype.ofFinite _
  let x : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨B⟩ := Grid.exists_grid s
  obtain ⟨w,hw⟩ := regular_basis grp s K S B hn x
  let e := LinearEquiv.ofBijective _ hw
  have e₁ := e.finrank_eq
  rw [Module.finrank_pi_fintype,lower_dimension K hn,sum_const,card_univ,smul_eq_mul,
    ← Nat.card_eq_fintype_card,unipotent,inside_order s _ hn,S.card_eq_multiplicity] at e₁
  rw [← e₁,mul_assoc,mul_comm (_ : ℕ).factorial]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  obtain ⟨b,hb⟩ := stair_power p a
  have hd := aut_divisor s ha
  rw [hb] at hd ⊢
  exact Nat.pow_le_pow_right hp.out.pos
    ((hp.out.pow_dvd_iff_le_factorization (ne_of_gt Nat.card_pos)).mp hd)

omit hp in
include s in
theorem letters :
    n = Nat.card P * Nat.card (Index P (Letter n)) := by
  obtain ⟨B⟩ := Grid.exists_grid s
  have h := Nat.card_congr B.e
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Letter n),Small.letter_card] at h
  exact h.symm

end Marks

end LieVertices

end
end CommutingLifts
