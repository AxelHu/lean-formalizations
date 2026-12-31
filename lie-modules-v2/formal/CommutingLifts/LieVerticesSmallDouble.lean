module

public import CommutingLifts.LieVerticesSmallSeparation

/-!
# Disjoint differences on points and pairs

Two disjoint differences kill the action on points, while their
product on pairs supplies a proper projector whenever the tabloid
entry is nonzero. This handles in particular odd degrees at least
five in characteristic two, with no simple-module classification.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Equiv Actual

variable (K : Type) [Field K] {n a b c d : ℕ}

def double (n a b c d : ℕ) : GroupRing K n :=
  (1 - monomial K (letterSwap n a b)) * (1 - monomial K (letterSwap n c d))

theorem point_swap (ha : a ∈ Icc 1 n) (hb : b ∈ Icc 1 n) (i : ℕ) (r : K) :
    pointRep K n (monomial K (letterSwap n a b)) (Finsupp.single i r) =
      Finsupp.single (swap a b i) r := by
  rw [point_monomial, Finsupp.mapDomain_single, swap_apply a b ha hb]

theorem double_kills (ha : a ∈ Icc 1 n) (hb : b ∈ Icc 1 n)
    (hc : c ∈ Icc 1 n) (hd : d ∈ Icc 1 n)
    (h₁ : c ≠ a) (h₂ : c ≠ b) (h₃ : d ≠ a) (h₄ : d ≠ b) :
    pointRep K n (double K n a b c d) = 0 := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.zero_apply]
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]
  | add u v hu hv => rw [map_add,hu,hv,add_zero]
  | single i r =>
    rw [double,map_mul,mul_apply_eq_comp,
      map_sub (pointRep K n) 1 (monomial K (letterSwap n c d)),map_one,LinearMap.sub_apply,
      one_apply_eq_self,point_swap K hc hd]
    by_cases hi : i = c ∨ i = d
    · rw [map_sub,map_sub,map_one,LinearMap.sub_apply,LinearMap.sub_apply,one_apply_eq_self,
        one_apply_eq_self,point_swap K ha hb,point_swap K ha hb]
      rcases hi with rfl | rfl <;> simp [swap_apply_def,h₁,h₂,h₃,h₄]
    · push Not at hi
      rw [swap_apply_of_ne_of_ne hi.1 hi.2,sub_self,map_zero]

theorem pair_split (hn : 5 ≤ n) (hb : b ≤ n) (ht : b = 4 ∨ b = 8)
    (he : entry K n b ≠ 0) : Decomposable (GroupRing K n) (lie K n) := by
  let : StablePowers (GroupRing K n) := group_ring_regular K n
  let ψ : GroupRing K n →+* Module.End K (ℕ →₀ K) := (pointRep K n).toRingHom
  refine entry_split (B := Module.End K (ℕ →₀ K)) (pairRep K n) ψ (pair_nonzero K ht) he
    (pair_operator K hn hb ht) ?_ ?_
  swap
  · exact point_nonzero K (n := n) (by omega)
  change pointRep K n (monomial K (mover n b) * anti K n) = 0
  rw [map_mul]
  suffices pointRep K n (anti K n) = 0 by rw [this,mul_zero]
  unfold anti
  apply double_kills K (a := 1) (b := 4) (c := 5) (d := 3) <;>
    first | decide | rw [mem_Icc]; omega

theorem char_two_split [CharP K 2] (hn : 5 ≤ n) (ho : ¬ 2 ∣ n) :
    Decomposable (GroupRing K n) (lie K n) := by
  apply pair_split K hn (b := 4) (by omega) (.inl rfl)
  have h₂ : (2 : K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
  rw [tabloid_linear K n hn,h₂,sub_zero]
  exact mt (CharP.cast_eq_zero_iff K 2 n).mp ho

end
end CommutingLifts.LieVertices.Small
