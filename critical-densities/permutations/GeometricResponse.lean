import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! ### OrderSeries -/

noncomputable section

open scoped Classical BigOperators

namespace PermutationGap

/-! Two squared geometric responses. The linear factor in the last
term tracks the effect of the off-diagonal perturbation. -/

open Real

def M : ℝ := 1000001
def a : ℝ := 5/6
def b : ℝ := 75/101
def r : ℝ := 0.84
def k : ℝ := 1 - 6/M

def wave (x y d : ℝ) (j : ℕ) := x^j + y^j + d * j * r^j

def total (x y d : ℝ) :=
  (1-x*x)⁻¹ + (1-y*y)⁻¹ + 2*(1-x*y)⁻¹ +
    2*d*(x*r/(1-x*r)^2) + 2*d*(y*r/(1-y*r)^2) +
    d^2 * (r*r*(1+r*r)/(1-r*r)^3)

def lower (j : ℕ) := 24.994 / M^2 * wave (k*a) (k*b) 0 j
def upper (j : ℕ) := 25.006 / M^2 * wave a b (20 / (M*r)) j
def lo := (24.994 / M^2)^2 * total (k*a) (k*b) 0
def hi := (25.006 / M^2)^2 * total a b (20 / (M*r))

lemma choose_cast (n : ℕ) :
    2 * (((n+2).choose 2 : ℕ) : ℝ) = ((n:ℝ)+1) * (n+2) := by
  have hn : 2 * (n+2).choose 2 = (n+1)*(n+2) := by
    have e := Nat.descFactorial_eq_factorial_mul_choose (n+2) 2
    simpa [Nat.descFactorial, Nat.factorial] using e.symm
  exact_mod_cast hn

lemma first {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun n : ℕ => (n:ℝ)*x^n) (x/(1-x)^2) := by
  exact hasSum_coe_mul_geometric_of_norm_lt_one
    (by rw [Real.norm_eq_abs, abs_of_nonneg hx]; exact hx')

lemma second {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun n : ℕ => (n:ℝ)^2*x^n) (x*(1+x)/(1-x)^3) := by
  have hc := (hasSum_choose_mul_geometric_of_norm_lt_one 2
    (show ‖x‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg hx]; exact hx')).mul_left (2:ℝ)
  have H := (hc.sub ((first hx hx').mul_left 3)).sub
    ((hasSum_geometric_of_lt_one hx hx').mul_left 2)
  convert H.congr_fun (g := fun n : ℕ => (n:ℝ)^2*x^n) (fun n => by
    dsimp only
    rw [← mul_assoc 2 _ (x^n), choose_cast]
    ring) using 1
  have hn : 1-x ≠ 0 := by linarith
  field_simp
  ring

lemma wave_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x < 1)
    (hy' : y < 1) (d : ℝ) :
    HasSum (fun j => wave x y d j ^ 2) (total x y d) := by
  have hr : 0 < r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  have h1 := hasSum_geometric_of_lt_one (mul_nonneg hx hx)
    ((mul_le_of_le_one_right hx hx'.le).trans_lt hx')
  have h2 := hasSum_geometric_of_lt_one (mul_nonneg hy hy)
    ((mul_le_of_le_one_right hy hy'.le).trans_lt hy')
  have h3 := (hasSum_geometric_of_lt_one (mul_nonneg hx hy)
    ((mul_le_of_le_one_right hx hy'.le).trans_lt hx')).mul_left 2
  have h4 := (first (mul_nonneg hx hr.le)
    ((mul_le_of_le_one_right hx hr'.le).trans_lt hx')).mul_left (2*d)
  have h5 := (first (mul_nonneg hy hr.le)
    ((mul_le_of_le_one_right hy hr'.le).trans_lt hy')).mul_left (2*d)
  have h6 := (second (mul_nonneg hr.le hr.le)
    ((mul_le_of_le_one_right hr.le hr'.le).trans_lt hr')).mul_left (d^2)
  apply (((((h1.add h2).add h3).add h4).add h5).add h6).congr_fun
  intro n
  simp only [wave, mul_pow]
  ring

theorem lower_total : HasSum (fun j => lower j ^ 2) lo := by
  have H := (wave_sq (x := k*a) (y := k*b)
    (by norm_num [k,M,a]) (by norm_num [k,M,b])
    (by norm_num [k,M,a]) (by norm_num [k,M,b]) 0).mul_left ((24.994 / M^2)^2)
  exact H.congr_fun (fun j => mul_pow _ _ _)

theorem upper_total : HasSum (fun j => upper j ^ 2) hi := by
  have H := (wave_sq (x := a) (y := b)
    (by norm_num [a]) (by norm_num [b]) (by norm_num [a]) (by norm_num [b])
    (20/(M*r))).mul_left ((25.006 / M^2)^2)
  exact H.congr_fun (fun j => mul_pow _ _ _)

end PermutationGap
end

/-! ### OrderNumbers -/

noncomputable section

open scoped Classical BigOperators

namespace PermutationGap

/-! The two totals are certified over the entire closed bias interval.
All constants below are rational numbers in ℝ. -/

def left : ℝ := 0.20764864052
def right : ℝ := 0.20764864061
def weight (p : ℝ) := p*(1-p)

lemma certified_low :
    1.817 / 10^22 < weight left ^ 2 * lo := by
  norm_num [weight, left, lo, total, k, a, b, r, M]

lemma certified_high :
    weight right ^ 2 * hi < 1.820 / 10^22 := by
  norm_num [weight, right, hi, total, a, b, r, M]

lemma low_pos : 0 ≤ lo := by
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds lower_total.tendsto_sum_nat
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma high_pos : 0 ≤ hi := by
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds upper_total.tendsto_sum_nat
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma weight_mono {p p' : ℝ} (hl : 0 ≤ p) (hh : p' ≤ 1/2) (hle : p ≤ p') :
    weight p ^ 2 ≤ weight p' ^ 2 := by
  have h : weight p ≤ weight p' := by
    unfold weight
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 1-p'-p by linarith)]
  exact pow_le_pow_left₀ (mul_nonneg hl (by linarith)) h 2

theorem enclosure {p v : ℝ} (hp : left ≤ p) (hp' : p ≤ right)
    (hlo : weight p ^ 2 * lo ≤ v) (hhi : v ≤ weight p ^ 2 * hi) :
    1.817 / 10^22 < v ∧ v < 1.820 / 10^22 := by
  have h0 : 0 ≤ left := by norm_num [left]
  have h1 : right ≤ 1/2 := by norm_num [right]
  have hl := weight_mono h0 (hp'.trans h1) hp
  have hr := weight_mono (h0.trans hp) h1 hp'
  exact ⟨certified_low.trans_le ((mul_le_mul_of_nonneg_right hl low_pos).trans hlo),
    (hhi.trans (mul_le_mul_of_nonneg_right hr high_pos)).trans_lt certified_high⟩

end PermutationGap
end
