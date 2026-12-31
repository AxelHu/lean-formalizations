module
public import CommutingLifts.LieVerticesColumnRecord

/-!
# Annihilation in every characteristic, including two
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

open Dynkin Adjacent Equiv

variable {K : Type} [Field K] {n : ℕ} {e : Profile} {i j : ℕ}

theorem monomial_rel (K : Type) [Field K] (n : ℕ) :
    Relations (fun i => monomial K (Adjacent.simple n i)) n where
  invol i hi hn := by simp only [monomial, ← map_mul, (relations n).invol i hi hn, map_one]
  apart i j hi hij hj := by
    simp only [monomial, ← map_mul, (relations n).apart i j hi hij hj]
  braid i hi hn := by simp only [monomial, ← map_mul, (relations n).braid i hi hn]

theorem long_swap {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (hn : j < n) :
    letterSwap n i (j+1) = Adjacent.simple n j * letterSwap n i j * Adjacent.simple n j := by
  apply Perm.ofSubtype_injective
  have i₀ : i ∈ Icc 1 n := mem_Icc.mpr ⟨hi,by omega⟩
  rw [map_mul,map_mul,simple_val (show 1 ≤ j by omega) hn,
    Dynkin.swap_apply _ _ i₀ (mem_Icc.mpr ⟨by omega,by omega⟩),
    Dynkin.swap_apply _ _ i₀ (mem_Icc.mpr ⟨by omega,by omega⟩),
    swap_mul_swap_mul_swap (by omega) (by omega), swap_comm]

theorem block_swap (K : Type) [Field K] (he : Depth (depth e) n) (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ n) (hs : ∀ t, i ≤ t → t < j → 0 < depth e t) :
    alternatingElt K n e * monomial K (letterSwap n i j) = -alternatingElt K n e := by
  induction j with
  | zero => omega
  | succ j ih =>
    have ha : alternatingElt K n e * monomial K (Adjacent.simple n j) = -alternatingElt K n e :=
      alternating (monomial_rel K n) he le_rfl hj (hs j (by omega) (by omega))
    rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl|hlt
    · exact ha
    · have hb := ih hlt (by omega) (fun t ht h => hs t ht (by omega))
      rw [long_swap hi hlt hj]
      change _ * MonoidAlgebra.of K _ _ = _
      rw [map_mul,map_mul,← mul_assoc,← mul_assoc]
      unfold monomial at ha hb
      rw [ha,neg_mul,hb,neg_neg,ha]

def idx (x : Letter n) := x.val - 1

theorem idx_succ (x : Letter n) : idx x + 1 = x.val :=
  Nat.sub_add_cancel (mem_Icc.mp x.property).1

theorem idx_lt (x : Letter n) : idx x < n := by
  have := (mem_Icc.mp x.property).2
  have := idx_succ x
  omega

theorem swap_right (K : Type) [Field K] (he : Depth (depth e) n) {x y : Letter n}
    (hne : x ≠ y) (hxy : start (depth e) (idx x) = start (depth e) (idx y)) :
    alternatingElt K n e * monomial K (swap x y) = -alternatingElt K n e := by
  wlog hlt : x.val < y.val generalizing x y with H
  · rw [swap_comm]
    exact H hne.symm hxy.symm (by have : x.val ≠ y.val := fun h => hne (Subtype.ext h); omega)
  have h := block_swap K he (mem_Icc.mp x.property).1 hlt (mem_Icc.mp y.property).2
  rw [letterSwap, dite_eq_left ⟨x.property,y.property⟩] at h
  apply h
  intro t ht ht'
  refine he.active (idx_lt y) ?_ ?_
  · rw [← hxy]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (by have := idx_succ x; omega)
  · have := idx_succ y
    omega

theorem paired_zero {M : Type} [AddCommGroup M] [Module K M] [Module (GroupRing K n) M]
    [IsScalarTower K (GroupRing K n) M] {a : GroupRing K n} (v : M) (q : Sn n)
    (hq : q ≠ 1) (hs : q*q = 1) (ha : a * monomial K q = -a)
    (hv : monomial K q • v = v) : a • v = 0 := by
  have he : a = ∑ g : Sn n, a.coeff g • monomial K g := by
    ext g
    simp [MonoidAlgebra.coeff_sum,monomial,MonoidAlgebra.of_apply]
  have hq' : q⁻¹ = q := inv_eq_of_mul_eq_one_left hs
  rw [he,sum_smul]
  apply Finset.sum_involution (fun g _ => g*q)
  · intro g _
    have hc := congrArg (fun z : GroupRing K n => z.coeff g) ha
    simp only [monomial,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_mul_single_apply,
      hq',mul_one,MonoidAlgebra.coeff_neg,_root_.neg_apply] at hc
    rw [hc,neg_smul]
    unfold monomial at hv ⊢
    rw [map_mul,neg_smul,smul_assoc,smul_assoc,mul_smul,hv,add_neg_cancel]
  · exact fun g _ _ h => hq (mul_left_cancel (h.trans (mul_one g).symm))
  · exact fun _ _ => mem_univ _
  · intro g _
    rw [mul_assoc, hs, mul_one]

end Packed

end LieVertices

end
end CommutingLifts
