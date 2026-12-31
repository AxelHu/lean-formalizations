module

public import CommutingLifts.LieVerticesSmallDouble
public import Mathlib.GroupTheory.Perm.Sign

/-!
# The sign twist of the point representation

We work with permutations of the active alphabet, extended by the
identity on all other letters. A cycle of length j + 1 is obtained by
multiplying the preceding one by the transposition (j, j + 1) on the
left. This fixes the sign and order conventions for the twisted action.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Equiv

variable (K : Type) [Field K] {n i j : ℕ}

def sgn (g : Sn n) : K := ((Perm.sign g : ℤ) : K)

theorem sgn_swap (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n) (hne : i ≠ j) :
    sgn K (letterSwap n i j) = -1 := by
  have hd : (⟨i,hi⟩ : Letter n) ≠ ⟨j,hj⟩ := fun h => hne (congrArg Subtype.val h)
  unfold sgn letterSwap
  rw [dite_eq_left ⟨hi,hj⟩,Perm.sign_swap hd]
  simp

private theorem ext_nat {g h : Sn n} (he : ∀ k : ℕ, Perm.ofSubtype g k = Perm.ofSubtype h k) :
    g = h := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  simpa only [Perm.ofSubtype_apply_of_mem _ x.property] using he x

theorem cycle_succ (hj : 1 ≤ j) (hn : j+1 ≤ n) :
    cycle n (j+1) = letterSwap n j (j+1) * cycle n j := by
  apply ext_nat
  intro k
  rw [map_mul,Perm.mul_apply,swap_apply _ _ (mem_Icc.mpr (by omega))
    (mem_Icc.mpr (by omega)),cycle_apply (by omega),cycle_apply (by omega)]
  simp only [turn,swap_apply_def]
  split_ifs <;> omega

theorem sgn_cycle (hj : 1 ≤ j) (hn : j ≤ n) :
    sgn K (cycle n j) = (-1 : K) ^ (j-1) := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h : cycle n 1 = 1 := by
      apply ext_nat
      intro k
      rw [cycle_apply ⟨le_rfl,hn⟩,map_one,Perm.one_apply]
      unfold turn
      split_ifs <;> omega
    simp [sgn,h]
  | succ j hj ih =>
    have hm (a b : Sn n) : sgn K (a*b) = sgn K a * sgn K b := by
      rw [sgn,sgn,sgn,map_mul,Units.val_mul,Int.cast_mul]
    rw [cycle_succ hj hn,hm,sgn_swap K (mem_Icc.mpr (by omega))
      (mem_Icc.mpr (by omega)) (by omega),ih (by omega),
      show j+1-1 = (j-1)+1 by omega,pow_succ']

def signed (n : ℕ) : GroupRing K n →ₐ[K] Module.End K (ℕ →₀ K) :=
  MonoidAlgebra.lift K _ _
    { toFun := fun g => sgn K g • pointRep K n (monomial K g)
      map_one' := by simp only [sgn,monomial,map_one,Units.val_one,Int.cast_one,one_smul]
      map_mul' := fun g h => by
        simp only [sgn,monomial,map_mul,Units.val_mul,Int.cast_mul]
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul] }

theorem signed_atom (g : Sn n) (i : ℕ) :
    signed K n (monomial K g) (atom K i) = sgn K g • atom K (Perm.ofSubtype g i) := by
  unfold signed monomial
  rw [MonoidAlgebra.lift_of]
  change sgn K g • pointRep K n (monomial K g) (atom K i) = _
  rw [atom,point_monomial,Finsupp.mapDomain_single]

theorem signed_swap (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n) (hne : i ≠ j) (k : ℕ) :
    signed K n (monomial K (letterSwap n i j)) (atom K k) = -atom K (swap i j k) := by
  rw [signed_atom,sgn_swap K hi hj hne,swap_apply _ _ hi hj,neg_one_smul]

theorem signed_step {m : ℕ} (hm : m+2 ≤ n) (k : ℕ) :
    signed K n (omegaAux K n (m+1)) (atom K k) =
      signed K n (omegaAux K n m) (atom K k) -
        (-1 : K) ^ (m+1) • signed K n (omegaAux K n m) (atom K (turn (m+2) k)) := by
  rw [omegaAux,mul_sub,mul_one,map_sub,map_mul,LinearMap.sub_apply,
    mul_apply_eq_comp,signed_atom,map_smul,cycle_apply (by omega),sgn_cycle K (by omega) hm]
  rfl

end
end CommutingLifts.LieVertices.Small
