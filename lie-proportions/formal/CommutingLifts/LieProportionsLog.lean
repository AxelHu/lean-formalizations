module
public import CommutingLifts.LieProportionsSeries
public import Mathlib.RingTheory.PowerSeries.Log

/-!
# Formal logarithms and the finite weighted-word identity
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Series

open PowerSeries Radius

theorem log_diff (f : PS) (hf : constantCoeff f = 1) :
    derivative (logOf f) * f = derivative f := by
  have h : HasSubst (f - 1) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_sub, hf, map_one, sub_self])
  have hsub : (derivative (log ℝ)).subst (f-1) * f = 1 := by
    have e := congrArg (substAlgHom (R := ℝ) h)
      (derivative_log_mul_one_add_X (A := ℝ))
    rw [map_mul, map_add, map_one, coe_substAlgHom, subst_X h] at e
    simpa using e
  rw [logOf_eq, derivative_subst h, map_sub, derivative_one, sub_zero,
    mul_right_comm, hsub, one_mul]

theorem log_product (f g : PS) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf (f*g) = logOf f + logOf g := by
  let : HasUniqueDiv ℝ := .of_module_rat ℝ
  have hfg : constantCoeff (f*g) = 1 := by rw [map_mul, hf, hg, one_mul]
  have hu : IsUnit (f*g) := isUnit_iff_constantCoeff.mpr (by rw [hfg]; exact isUnit_one)
  refine derivative.ext (hu.mul_left_inj.mp ?_) ?_
  · rw [log_diff _ hfg, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add]
    calc
      _ = f * (derivative (logOf g) * g) + g * (derivative (logOf f) * f) := by
          rw [log_diff _ hg, log_diff _ hf]
      _ = _ := by ring
  · rw [constantCoeff_logOf hfg, map_add, constantCoeff_logOf hf, constantCoeff_logOf hg, zero_add]

theorem log_power (f : PS) (hf : constantCoeff f = 1) (d : ℕ) :
    logOf (f^d) = d • logOf f := by
  induction d with
  | zero =>
    have e := log_product 1 f (by simp) hf
    rw [one_mul] at e
    simpa using (add_right_cancel (show logOf (1:PS) + logOf f = 0 + logOf f by rw [← e, zero_add]))
  | succ d ih =>
    rw [pow_succ, log_product _ _ (by rw [map_pow, hf, one_pow]) hf, ih, succ_nsmul]

def cost (f : PS) (n : ℕ) : ℝ := -coeff n (logOf (1 - f))

theorem split_cost (m p n : ℕ) :
    cost (C R * X) n = cost (shifted (rejected m p)) n + cost (shifted (letter m p)) n +
      size m * cost (C (point m) * X) n := by
  have h₀ : constantCoeff (1 - shifted (rejected m p)) = 1 := by simp
  have h₁ : constantCoeff (1 - shifted (letter m p)) = 1 := by simp
  have hs : constantCoeff (1 - C (point m) * X) = 1 := by simp
  unfold cost
  rw [← product m p, log_product _ _ (by rw [map_mul, h₀, h₁, one_mul])
    (by rw [map_pow, hs, one_pow]), log_product _ _ h₀ h₁, log_power _ hs, map_add, map_add,
    map_nsmul, nsmul_eq_mul]
  unfold size
  push_cast
  ring

theorem cost_level (f : PS) (hf : constantCoeff f = 0) (n : ℕ) :
    cost f n = ∑ j ∈ range n, coeff n (f^(j+1)) / (j+1 : ℝ) := by
  have h : HasSubst (-f) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  rw [cost, logOf_eq, show 1 - f - 1 = -f by ring, coeff_subst' h,
    finsum_eq_sum_of_support_subset (s := range (n+1)), sum_range_succ']
  · rw [coeff_log 0, ite_eq_left rfl, zero_smul, add_zero, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [coeff_log, ite_eq_right (Nat.succ_ne_zero j),
      show (-f) ^ (j+1) = ((-1:ℝ)^(j+1)) • f^(j+1) by rw [← smul_pow, neg_one_smul],
      map_smul, smul_eq_mul, smul_eq_mul]
    change -((↑(((-1:ℚ) ^ (j+1+1)) / ((j+1 : ℕ) : ℚ)) : ℝ) * _) = _
    push_cast
    rw [pow_succ _ (j+1)]
    have hid : (-1:ℝ)^(j+1) * (-1:ℝ)^(j+1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      _ = ((-1:ℝ)^(j+1) * (-1:ℝ)^(j+1)) * (coeff n (f^(j+1)) / (j+1:ℝ)) := by ring
      _ = _ := by rw [hid, one_mul]
  · intro j hj
    rw [mem_coe, mem_range]
    by_contra! he
    have hd := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (show constantCoeff (-f) = 0 by simp [hf])) j
    have hz := X_pow_dvd_iff.mp hd n (by omega)
    exact (Function.mem_support.mp hj) (by rw [hz, smul_zero])

end Series

end LieProportions

end
end CommutingLifts
