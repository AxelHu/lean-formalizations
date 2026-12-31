import LocalTiles.Readings

/-! # Explicit geometric and information costs -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Exponents

variable {d n k : ℕ} {H δ ε C a b m χ ρ σ τ : ℝ}

lemma rate (d : ℕ) (H : ℝ) :
    chartBound d (exp H) = chartBound d 1 * exp (2*H) := by
  rw [chartBound,chartBound,two_mul,exp_add]
  ring

lemma base_rate (d : ℕ) (h : 0 ≤ H) :
    base d (chartBound d (exp H)) ≤ base d (chartBound d 1)*exp (2*H) := by
  rw [base,base,rate]
  have hh := one_le_exp (by positivity : 0 ≤ 2*H)
  linarith only [hh,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) d)]

def premium (d : ℕ) := 2*((d:ℝ)+1)+2

lemma factor_rate (d : ℕ) (h : 0 ≤ H) :
    amp d (chartBound d (exp H)) (d+1) ≤
      amp d (chartBound d 1) (d+1)*exp ((2*((d:ℝ)+1))*H) := by
  have hh := zero_le_one.trans (one_base d (chart_nn d (exp H)))
  rw [amp,amp,show 2*((d:ℝ)+1)*H = ((d+1:ℕ):ℝ)*(2*H) by push_cast; ring,
    exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left (base_rate d h) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (mul_assoc _ _ _).symm) _

lemma width_rate (d : ℕ) (h : 0 ≤ H) (b : ℝ) :
    width d (exp H) (4*exp (H-b)*2) ≤
      width d 1 8 * exp ((premium d + 1)*H-b) := by
  have hh := chart_nn d (exp H)
  have hd := diameter_nn d
  unfold width spanBound
  refine (mul_le_mul_of_nonneg_right (factor_rate d h) (by positivity)).trans_eq ?_
  rw [rate,premium,show (2*((d:ℝ)+1)+2+1)*H-b =
    2*((d:ℝ)+1)*H + (2*H+(H-b)) by ring,
    exp_add,exp_add]
  ring

lemma anchor_rate (d : ℕ) (H b : ℝ) :
    ChartMove.anchorLimit d (4*exp (H-b)) (exp H) =
      ChartMove.anchorLimit d 4 1 * exp (3*H-b) := by
  rw [ChartMove.anchorLimit,ChartMove.anchorLimit,
    show 3*H-b = (H-b)+(H+H) by ring,exp_add,exp_add]
  ring

end Exponents

section Prices

variable {d n k : ℕ} {H δ ε C a b m χ ρ σ τ : ℝ}

def firstCost (d : ℕ) :=
  FlagTiles.price d 1 + (d:ℝ)^2 * log (1+FlagTiles.factor d 1*(1+2*FlagTiles.diameter d))

lemma local_rate (d n : ℕ) (h : 0 ≤ H) :
    localCost d n (exp H) 2 ≤ log n + (firstCost d + 2*(d:ℝ)^2*H) := by
  let R := FlagTiles.factor d 1*(1+2*FlagTiles.diameter d)
  have hr : 0 ≤ R := mul_nonneg (factor_nn _ _) (add_nonneg zero_le_one
    (mul_nonneg (by norm_num) (diameter_nn _)))
  have he : 1 ≤ exp (2*H) := one_le_exp (by positivity)
  have hf : FlagTiles.factor d (exp H)*(1+2*FlagTiles.diameter d) = R*exp (2*H) := by
    unfold R FlagTiles.factor
    rw [two_mul H,exp_add]
    ring
  rw [localCost,hf]
  apply add_le_add le_rfl
  have hp := FlagTiles.inflation_nn d
  have hy : FlagTiles.price d (R*exp (2*H)) ≤
      FlagTiles.price d ((1+R)*exp (2*H)) := by
    unfold FlagTiles.price
    gcongr
    linarith
  refine (hy.trans (FlagTiles.price_le (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right hr) he))).trans_eq ?_
  rw [log_mul (by positivity) (exp_ne_zero _),log_exp]
  unfold firstCost R
  ring

def fixedBill (d n k : ℕ) :=
  FlagWindows.extraBase d + (log n + (firstCost d + LocalTiles.allowance k))

lemma bill_rate (d n k : ℕ) (h : 0 ≤ H) :
    bill d n k (exp H) 2 (4*exp H) ≤ fixedBill d n k + 3*(d:ℝ)^2*H := by
  refine (add_le_add (FlagWindows.extra_price d h) (add_le_add (local_rate d n h)
    (le_refl (LocalTiles.allowance k)))).trans_eq ?_
  unfold fixedBill
  ring

end Prices

end LocalTiles
end
