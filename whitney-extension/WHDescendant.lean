import WHCap

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight
variable (w : Weight)

/-- We include u i itself in the tail as in Section 3.1 of
    arXiv:2010.00103v2. All indices of quotients are zero based. -/
def tau (i : ℕ) : ℝ := ((i:ℝ)+1) / w.u i + w.R i

def descQuot (i : ℕ) : ℝ := ((i:ℝ)+1) / w.tau i

/-- Descendant before normalization by (tau 0)^k. -/
def S (k : ℕ) : ℝ := ∏ i ∈ range k, w.descQuot i

lemma tau_pos (i : ℕ) : 0 < w.tau i :=
  add_pos (div_pos (by positivity) (w.positive _)) (w.R_pos _)

lemma desc_pos (i : ℕ) : 0 < w.descQuot i :=
  div_pos (by positivity) (w.tau_pos _)

lemma S_pos (k : ℕ) : 0 < w.S k := prod_pos fun i _ => w.desc_pos i

/-- Bound the initial part of a tail by a rectangle. -/
lemma tau_rectangle {i k : ℕ} (hi : i < k) :
    w.tau i ≤ (k:ℝ) / w.u i + w.R (k-1) := by
  induction k, hi using Nat.le_induction with
  | base => simp [tau]
  | succ k hk ih =>
    have ht := w.R_decomp (k-1)
    have hpos : 1 ≤ k := by omega
    rw [Nat.sub_add_cancel hpos] at ht
    have hu := one_div_le_one_div_of_le (w.positive i)
      (w.mono (show i ≤ k-1 by omega))
    rw [Nat.add_sub_cancel, Nat.cast_succ, add_div]
    rw [ht] at ih
    linarith

lemma desc_le_min {k i : ℕ} (hi : i < k) :
    w.descQuot i ≤ min (w.u i) (w.level k) := by
  apply le_min
  · have hu : ((i:ℝ)+1)/w.u i ≤ w.tau i :=
      le_add_of_nonneg_right (w.R_pos _).le
    rw [div_le_iff₀ (w.positive _)] at hu
    exact (div_le_iff₀ (w.tau_pos _)).mpr (hu.trans_eq (mul_comm _ _))
  · have hr : w.R (k-1) ≤ w.tau i :=
      (w.R_anti.antitone (show i ≤ k-1 by omega)).trans
        (le_add_of_nonneg_left (div_nonneg (by positivity) (w.positive _).le))
    exact div_le_div₀ (by positivity) (by exact_mod_cast hi) (w.R_pos _) hr

/-- The factor 2*k/(i+1) accounts for both terms of tau. -/
lemma min_le_desc {k i : ℕ} (hi : i < k) :
    ((i:ℝ)+1) * min (w.u i) (w.level k) ≤ 2*k * w.descQuot i := by
  let z := min (w.u i) (w.level k)
  have hz : 0 < z := lt_min (w.positive _) (w.level_pos (by omega))
  have h1 : z * ((k:ℝ) / w.u i) ≤ k := by
    have hu := w.positive i
    calc
      _ ≤ w.u i * ((k:ℝ) / w.u i) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = k := by field_simp
  have h2 : z * w.R (k-1) ≤ k :=
    (le_div_iff₀ (w.R_pos _)).mp (min_le_right _ _)
  have h3 : z * w.tau i ≤ 2*k := by
    refine (mul_le_mul_of_nonneg_left (w.tau_rectangle hi) hz.le).trans ?_
    rw [mul_add, two_mul]
    exact add_le_add h1 h2
  change ((i:ℝ)+1) * z ≤ 2*k * (((i:ℝ)+1) / w.tau i)
  rw [← mul_div_assoc, le_div_iff₀ (w.tau_pos _), mul_assoc]
  exact (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (i:ℝ)+1)).trans_eq (mul_comm _ _)

theorem S_le_L (k : ℕ) : w.S k ≤ w.L k := by
  rw [L_product]
  exact prod_le_prod (fun i _ => (w.desc_pos _).le)
    (fun i hi => w.desc_le_min (mem_range.mp hi))

/-- Universal comparison. No moderate growth and no assumption on doubled
    indices is used. The coefficient (2*k)^k/k! is sharp for k ≥ 2. -/
theorem L_le_S_exact (k : ℕ) :
    (k.factorial:ℝ) * w.L k ≤ (2*k : ℝ)^k * w.S k := by
  have h1 : (k.factorial:ℝ) = ∏ i ∈ range k, ((i:ℝ)+1) := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    simp
  have h2 : (2*k:ℝ)^k = ∏ _i ∈ range k, (2*k:ℝ) := by rw [prod_const, card_range]
  rw [h1, h2, L_product, capProduct, S, ← prod_mul_distrib, ← prod_mul_distrib]
  rcases k.eq_zero_or_pos with h|h
  · simp [h]
  exact prod_le_prod (fun i _ =>
    mul_nonneg (by positivity) (lt_min (w.positive i) (w.level_pos h)).le)
    (fun i hi => w.min_le_desc (mem_range.mp hi))

theorem L_le_S (k : ℕ) : w.L k ≤ (2*Real.exp 1)^k * w.S k := by
  have h := w.L_le_S_exact k
  have he : (k:ℝ)^k ≤ Real.exp 1 ^ k * k.factorial := by
    rw [← Real.exp_nat_mul, mul_one]
    exact (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
      (Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (k.factorial:ℝ))).mp
  rw [mul_pow] at h
  apply h.trans
  have hS := w.S_pos k
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^k)) hS.le).trans_eq
      (by rw [mul_pow]; ring)

end Weight

end MixedWhitney
