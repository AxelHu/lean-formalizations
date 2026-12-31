import FirstCut.Models

/-! # The margin and the two dimension regimes -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.FirstCut
open LocalTest.Masked.CutRecovery

section Schedule

/-- Exponents are measured in nats. u is the coarsening depth, t the
next contraction rate, c the slowest rate and S the log determinant
cost of the first k coordinates. q can be below the ambient k. -/
structure Rates (k : ℕ) where
  u : ℝ
  t : ℝ
  c : ℝ
  S : ℝ
  D : ℝ
  q : ℝ
  s : ℝ

def mass (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp a)
lemma mass_mul (a b : ℝ) : mass a * mass b = mass (a+b) := by
  rw [mass,mass,mass,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
lemma mass_inv (a : ℝ) : (mass a)⁻¹ = mass (-a) := by
  rw [mass,mass,exp_neg,ENNReal.ofReal_inv_of_pos (exp_pos _)]

lemma mass_zero {a : ℝ} (h : a < 0) :
    Tendsto (fun n : ℕ ↦ mass (a * n)) atTop (𝓝 0) := by
  have he := tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg h)
  simpa only [mass,Function.comp_def,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal he

namespace Rates

variable {k : ℕ} (p : Rates k)

/-- Exponent of the covering number of a typical word at depth u. -/
def boxes := k * p.u - p.S

/-- Net decay in the transverse test before the choice of slack. -/
def margin :=
  p.t - p.u - (p.s - p.u * p.D + p.boxes) - ((k:ℝ) - p.q) * (p.t - p.c)

/-- Loss in the explicit schedule per unit of slack. -/
def loss := 8 + ((k:ℝ) - p.q)

def scales (η : ℝ) (n : ℕ) : Scale where
  radius := exp (-(p.t - p.c + η) * n)
  diameter := exp (-p.u * n)
  gain := exp ((p.t - p.u - η) * n)
  width := exp ((η - p.t) * n) / 4
  det := exp ((-p.S - η) * n)
  small := mass ((η - p.q * (p.t - p.c + η)) * n)
  count := mass ((p.boxes + η) * n)
  heavy := mass ((p.boxes + 2 * η) * n)
  light := mass ((η - p.u * p.D) * n)
  density := mass ((p.s + η) * n)
  input := exp_pos _
  output := exp_pos _
  stretch := exp_pos _
  nondegenerate := exp_pos _
  thin := by
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),← exp_add]
    exact le_of_eq (congrArg exp (by ring))

theorem trimmed (η : ℝ) (n : ℕ) :
    (p.scales η n).count * (p.scales η n).heavy⁻¹ = mass (-η * n) := by
  simp only [scales,mass_inv,mass_mul]
  congr 1
  ring

end Rates

end Schedule

section Payment

namespace Rates
variable {k : ℕ} (p : Rates k) {δ η : ℝ}

private lemma combine {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (g d a b : ℝ) :
    ENNReal.ofReal ((exp g * δ * exp d)⁻¹ * (2 * exp a / exp b)^k) =
      mass (-(g + log δ + d) + k * (log 2 + a - b)) := by
  rw [mass,exp_add,exp_neg,exp_add,exp_add,exp_log hδ,exp_nat_mul,exp_sub,exp_add,
    exp_log (by norm_num : (0:ℝ) < 2)]

theorem payment (hδ : 0 < δ) (η : ℝ) (n : ℕ) :
    (p.scales η n).bill k δ =
      mass (k * log 2 - log δ) * mass ((p.loss * η - p.margin) * n) := by
  simp only [Scale.bill,Scale.fee,scales,combine hδ,mass_mul]
  congr 1
  unfold margin boxes loss
  ring

theorem vanishes (hδ : 0 < δ) (hη : p.loss * η < p.margin) :
    Tendsto (fun n ↦ (p.scales η n).bill k δ) atTop (𝓝 0) := by
  simp_rw [p.payment hδ]
  have h := ENNReal.Tendsto.const_mul (mass_zero (sub_neg.mpr hη))
    (a := mass (k * log 2 - log δ)) (Or.inr ENNReal.ofReal_ne_top)
  simpa only [mul_zero] using h

theorem small_loss (h : 0 < p.margin) : ∃ η : ℝ, 0 < η ∧ p.loss * η < p.margin := by
  have hh : 0 < |p.loss| + 1 := by positivity
  refine ⟨p.margin / (|p.loss| + 1),div_pos h hh,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ hh,mul_comm p.loss]
  exact mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt (lt_add_one _)) h

end Rates

end Payment

section Cases

namespace Rates
variable {k : ℕ} (p : Rates k) {δ η : ℝ}

lemma projected (hd : p.s = p.S + (p.D - k) * p.t) :
    p.margin = ((k:ℝ) + 1 - p.D) * (p.t - p.u) - ((k:ℝ) - p.q) * (p.t - p.c) := by
  rw [margin,boxes,hd]
  ring

lemma full (h : p.u < p.t) (hD : p.D < (k:ℝ) + 1)
    (hq : p.q = k) (hd : p.s = p.S + (p.D - k) * p.t) : 0 < p.margin := by
  rw [p.projected hd,hq,sub_self,zero_mul,sub_zero]
  exact mul_pos (sub_pos.mpr hD) (sub_pos.mpr h)

lemma integer (hd : p.s = p.S) (hq : p.q = k) (hD : p.D = k) :
    p.margin = p.t - p.u := by
  rw [margin,boxes,hd,hq,hD]
  ring

lemma line (p : Rates 1) (ha : p.c = p.u) (hb : p.S = p.u) (hd : p.s = p.u * p.D) :
    p.margin = p.q * (p.t - p.u) := by
  rw [margin,boxes,ha,hb,hd,Nat.cast_one]
  ring

lemma below_one (p : Rates 1) (ha : p.c = p.u) (hb : p.S = p.u) (hd : p.s = p.u * p.D)
    (h : p.u < p.t) (hq : 0 < p.q) : 0 < p.margin := by
  rw [p.line ha hb hd]
  exact mul_pos hq (sub_pos.mpr h)

end Rates

end Cases

end LocalTest.Masked.FirstCut
end
