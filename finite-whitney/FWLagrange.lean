import FWDepth
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Polynomial Real

lemma small_sum_of_products {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    {x : ℝ} (h : ∀ i, dist x (v i) ≤ 1) (k : ℕ) :
    |∑ t ∈ s.powersetCard k, ∏ a ∈ t, (x - v a)| ≤ (s.card.choose k : ℝ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have he : (s.card.choose k : ℝ) = ∑ _t ∈ s.powersetCard k, (1:ℝ) := by simp
  rw [he]
  exact sum_le_sum fun t _ => by
    rw [abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => by simpa [Real.dist_eq] using h i)

/-- Joint bound for all derivative orders up to n, at every point
at distance at most one from all nodes. -/
theorem lagrange_derivatives {n k : ℕ} (hk : k ≤ n) (P : ℝ[X]) (hP : P.natDegree ≤ n)
    (v : Fin (n+1) → ℝ) (hinj : Function.Injective v) {D : ℝ}
    (hr : ∀ i, exp (-D) ≤ ∏ j ∈ univ.erase i, dist (v i) (v j))
    (hy : ∀ i, |P.eval (v i)| ≤ 1)
    {x : ℝ} (hx : ∀ i, dist x (v i) ≤ 1) :
    |(derivative^[k] P).eval x| ≤
      k.factorial * ((n+1 : ℝ) * (exp D * (n.choose k : ℝ))) := by
  have hc : (univ : Finset (Fin (n+1))).card = n+1 := by simp
  have hlt : P.degree < ↑(univ : Finset (Fin (n+1))).card := by
    rw [hc]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hP)
  have hk' : k < (univ : Finset (Fin (n+1))).card := hc.symm ▸ Nat.lt_succ_of_le hk
  rw [Lagrange.eval_iterate_derivative_eq_sum hinj.injOn hlt hk' x, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  have hs : (n+1 : ℝ) * (exp D * (n.choose k : ℝ)) =
      ∑ _i : Fin (n+1), exp D * (n.choose k : ℝ) := by simp
  rw [hs]
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_div,abs_prod]
  apply mul_le_mul _ _ (abs_nonneg _) (exp_pos D).le
  · have hr' := hr i
    simp only [Real.dist_eq] at hr'
    rw [div_le_iff₀ ((exp_pos _).trans_le hr')]
    exact (hy i).trans ((show (1:ℝ) = exp D * exp (-D) by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]).le.trans
      (mul_le_mul_of_nonneg_left hr' (exp_pos _).le))
  · have hb := small_sum_of_products (univ.erase i) v hx
        ((univ : Finset (Fin (n+1))).card - (k+1))
    rw [card_erase_of_mem hi, hc, Nat.add_sub_cancel,
      Nat.add_sub_add_right, Nat.choose_symm hk] at hb
    rw [hc,Nat.add_sub_add_right]
    exact hb

end FiniteWhitney
