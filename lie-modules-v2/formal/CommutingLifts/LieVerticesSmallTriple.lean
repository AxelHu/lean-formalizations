module

public import CommutingLifts.LieVerticesSmallSign
public import CommutingLifts.LieVerticesSmallWever

/-!
# Twisted Dynkin eigenvectors

The signed point representation sends the first letter under the
Dynkin element to e₁ + e₂ − 2e₃ in all degrees at least three.
The Dynkin square identity then evaluates the action on this vector.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

variable (K : Type) [Field K] {n m i : ℕ}

def triple : ℕ →₀ K := atom K 1 + atom K 2 - (atom K 3 + atom K 3)

theorem triple_ne_zero : triple K ≠ 0 := by
  intro h
  have hi := DFunLike.congr_fun h 1
  simp [triple,atom] at hi

private theorem signed_away (hm : 2 ≤ m) (hn : m+1 ≤ n) (hi : m+1 < i) :
    signed K n (omegaAux K n m) (atom K i) = 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [signed_step K (m := 1) hn,show turn (1+2) i = i by unfold turn; split_ifs <;> omega]
    simp
  | succ m hm ih =>
    rw [signed_step K hn,show turn (m+2) i = i by unfold turn; split_ifs <;> omega,
      ih (by omega) (by omega),smul_zero,sub_zero]

private theorem signed_first_aux (hm : 2 ≤ m) (hn : m+1 ≤ n) :
    signed K n (omegaAux K n m) (atom K 1) = triple K := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hn' : 0+2 ≤ n := by omega
    rw [signed_step K (m := 1) hn,signed_step K hn',signed_step K hn']
    simp [omegaAux,turn,triple]
  | succ m hm ih =>
    rw [signed_step K hn,show turn (m+2) 1 = m+2 by rfl,
      signed_away K (i := m+2) hm (by omega) (by omega),smul_zero,sub_zero,ih (by omega)]

theorem signed_first (hn : 3 ≤ n) :
    signed K n (omegaElement K n) (atom K 1) = triple K :=
  signed_first_aux K (by omega) (by omega)

theorem signed_triple (hn : 3 ≤ n) :
    signed K n (omegaElement K n) (triple K) = (n : K) • triple K := by
  rw [← signed_first K hn,← mul_apply_eq_comp,← map_mul,dynkin_square K (by omega),
    map_smul,LinearMap.smul_apply]

end
end CommutingLifts.LieVertices.Small
