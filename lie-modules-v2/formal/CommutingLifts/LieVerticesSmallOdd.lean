module

public import CommutingLifts.LieVerticesSmallTriple

/-!
# Proper projectors in odd characteristic

For n ≥ 5 use g = (1 − (1 2))(1 − (4 5)). On the signed point
representation gω has eigenvalue 4n at e₁ + e₂ − 2e₃, while g
kills the ordinary point representation. In degree four, replacing
(4 5) with (3 4) gives eigenvalue 16 at e₁ + e₂ − e₃ − e₄.
These computations do not require the base field to be splitting.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Equiv Actual

variable (K : Type) [Field K] {n a b c d : ℕ}

theorem signed_double_atom (ha : a ∈ Icc 1 n) (hb : b ∈ Icc 1 n)
    (hc : c ∈ Icc 1 n) (hd : d ∈ Icc 1 n) (hab : a ≠ b) (hcd : c ≠ d) (k : ℕ) :
    signed K n (double K n a b c d) (atom K k) =
      atom K k + atom K (swap c d k) +
        (atom K (swap a b k) + atom K (swap a b (swap c d k))) := by
  rw [double,map_mul,mul_apply_eq_comp,map_sub,map_sub,map_one,LinearMap.sub_apply,
    one_apply_eq_self,LinearMap.sub_apply,one_apply_eq_self,signed_swap K hc hd hcd,
    sub_neg_eq_add,map_add,signed_swap K ha hb hab,signed_swap K ha hb hab]
  abel

theorem double_triple (hn : 5 ≤ n) :
    signed K n (double K n 1 2 4 5) (triple K) = ((2 : K) * 2) • triple K := by
  have hs := signed_double_atom K (a := 1) (b := 2) (c := 4) (d := 5) (n := n)
    (by rw [mem_Icc]; omega) (by rw [mem_Icc]; omega)
    (by rw [mem_Icc]; omega) (by rw [mem_Icc]; omega) (by decide) (by decide)
  rw [mul_smul,two_smul,two_smul]
  simp [triple,map_sub,map_add,hs,swap_apply_def]
  abel

theorem signed_split_of_five (hn : 5 ≤ n) (h₂ : (2 : K) ≠ 0) (hk : (n : K) ≠ 0) :
    Decomposable (GroupRing K n) (lie K n) := by
  let : StablePowers (GroupRing K n) := group_ring_regular K n
  refine entry_split (B := Module.End K (ℕ →₀ K)) (signed K n) (pointRep K n).toRingHom
    (g := double K n 1 2 4 5) (triple_ne_zero K) (mul_ne_zero hk (mul_ne_zero h₂ h₂))
    ?_ ?_ ?_
  · rw [map_mul,mul_apply_eq_comp,signed_triple K (by omega),map_smul,
      double_triple K hn,mul_smul (n : K) _ _]
  · apply double_kills K <;> first | decide | rw [mem_Icc]; omega
  · exact point_nonzero K (n := n) (by omega)

def quadruple : ℕ →₀ K := atom K 1 + atom K 2 - (atom K 3 + atom K 4)

theorem quadruple_ne_zero : quadruple K ≠ 0 := by
  intro h
  have hi := DFunLike.congr_fun h 1
  simp [quadruple,atom] at hi

theorem double_four :
    signed K 4 (double K 4 1 2 3 4) (triple K) = ((2 : K) * 2) • quadruple K := by
  have hs := signed_double_atom K (a := 1) (b := 2) (c := 3) (d := 4) (n := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [mul_smul,two_smul,two_smul]
  simp [triple,quadruple,map_sub,map_add,hs,swap_apply_def]
  abel

theorem signed_quadruple :
    signed K 4 (omegaElement K 4) (quadruple K) = ((2 : K) * 2) • triple K := by
  have hs₃ := signed_step K (m := 2) (n := 4) (by decide)
  have hs₂ := signed_step K (m := 1) (n := 4) (by decide)
  have hs₁ := signed_step K (m := 0) (n := 4) (by decide)
  rw [mul_smul,two_smul,two_smul,omegaElement,show 4-1 = 2+1 by rfl]
  simp only [quadruple,map_sub,map_add,hs₃,hs₂,hs₁]
  simp [turn,omegaAux,triple,show (-1 : K)^3 = -1 by simp [pow_succ]]
  abel

theorem signed_split_four (h₂ : (2 : K) ≠ 0) : Decomposable (GroupRing K 4) (lie K 4) := by
  let : StablePowers (GroupRing K 4) := group_ring_regular K 4
  have hc := mul_ne_zero h₂ h₂
  refine entry_split (B := Module.End K (ℕ →₀ K)) (signed K 4) (pointRep K 4).toRingHom
    (g := double K 4 1 2 3 4) (quadruple_ne_zero K) (mul_ne_zero hc hc) ?_ ?_ ?_
  · rw [map_mul,mul_apply_eq_comp,signed_quadruple,map_smul,double_four,
      mul_smul ((2 : K) * 2) _ _]
  · apply double_kills K <;> decide
  · exact point_nonzero K (n := 4) (by decide)

end
end CommutingLifts.LieVertices.Small
