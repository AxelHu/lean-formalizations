import WHDual
import LWOneSided
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import LWCharges

/-!
Alternating finite differences, geometric remainders, and the two estimates
used in the frequency test.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Difference

namespace Alternation

/-- Use the sign for which a list beginning with +,- gives a positive difference. -/
def diff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, i => f i
  | n+1, f, i => diff n f i - diff n f (i+1)

lemma signed {m : ℕ} {f : ℕ → ℝ}
    (hs : ∀ i ≤ m, 0 < (-1:ℝ)^i * f i) (j i : ℕ) (h : j+i ≤ m) :
    0 < (-1:ℝ)^i * diff j f i := by
  induction j generalizing i with
  | zero => exact hs i (by omega)
  | succ j ih =>
    have h1 := ih i (by omega)
    have h2 := ih (i+1) (by omega)
    rw [pow_succ, mul_neg_one, neg_mul] at h2
    rw [diff, mul_sub, sub_eq_add_neg]
    exact add_pos h1 h2

lemma diff_sum (f : ℕ → ℕ → ℝ) (k m i : ℕ) :
    diff m (fun l => ∑ j ∈ range k, f j l) i = ∑ j ∈ range k, diff m (f j) i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [diff, ih, ih, ← sum_sub_distrib]
    rfl

def grid (a h : ℝ) (i : ℕ) := a + i*h

lemma affine (a h : ℝ) (m : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    diff (m+1) (fun l => grid a h l * f l) i =
      grid a h i * diff (m+1) f i - ((m:ℝ)+1)*h * diff m f (i+1) := by
  have step (j : ℕ) : grid a h (j+1) = grid a h j + h := by
    unfold grid
    rw [Nat.cast_succ]
    ring
  induction m generalizing i with
  | zero =>
    simp only [diff,step,Nat.cast_zero]
    ring
  | succ m ih =>
    rw [diff, ih, ih, step i, Nat.cast_succ]
    simp only [diff]
    ring

theorem vanished (a h c : ℝ) (k m : ℕ) (hkm : k < m) (i : ℕ) :
    diff m (fun l => c * (grid a h l)^k) i = 0 := by
  induction k generalizing m i with
  | zero =>
    induction m generalizing i with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp [diff]
      | succ m =>
        rw [diff, ih (by omega), ih (by omega), sub_self]
  | succ k ih =>
    obtain _|m := m
    · omega
    simp_rw [pow_succ', mul_left_comm c (grid a h _)]
    rw [affine, ih _ (by omega), ih _ (by omega)]
    ring

/-- At m+1 successive frequencies, no polynomial of degree less than m
can have the alternating signs of the sampled wave. -/
theorem obstruction (a h : ℝ) (c : ℕ → ℝ) (m : ℕ)
    (hs : ∀ i ≤ m, 0 < (-1:ℝ)^i * (∑ j ∈ range m, c j * grid a h i ^ j)) :
    False := by
  have hd := signed (f := fun i => ∑ j ∈ range m, c j * grid a h i ^ j)
    hs m 0 (by omega)
  rw [pow_zero,one_mul, diff_sum (fun j i => c j * grid a h i ^ j),
    sum_eq_zero (fun j hj => vanished a h (c j) j m (mem_range.mp hj) 0)] at hd
  exact lt_irrefl _ hd

end Alternation

end Difference

section Series

lemma half_power_tail {f : ℕ → ℝ} {b V : ℝ} (hs : HasSum f b)
    (hf : ∀ k, |f k| ≤ V*(1/2:ℝ)^k) (m : ℕ) :
    |b - ∑ k ∈ range m, f k| ≤ 2*V*(1/2:ℝ)^m := by
  have hh := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h := hh.mul_left (V*(1/2:ℝ)^m)
  have ha : HasSum (fun k => f (k+m)) (b - ∑ k ∈ range m, f k) := by
    have hg := (summable_nat_add_iff m).mpr hs.summable
    convert hg.hasSum using 1
    have he := hg.hasSum.sum_range_add.unique hs
    linarith
  have hn (k : ℕ) : |f (k+m)| ≤ V*(1/2:ℝ)^m*(1/2:ℝ)^k :=
    (hf (k+m)).trans_eq (by rw [pow_add]; ring)
  have ht : V*(1/2:ℝ)^m*(1-1/2:ℝ)⁻¹ = 2*V*(1/2:ℝ)^m := by ring
  apply abs_le'.mpr
  constructor
  · exact (hasSum_le (fun k => (le_abs_self _).trans (hn k)) ha h).trans_eq ht
  · exact (hasSum_le (fun k => (neg_le_abs _).trans (hn k)) ha.neg h).trans_eq ht

lemma two_decay (m : ℕ) : (1/2:ℝ)^m ≤ Real.exp (-(m:ℝ)/2) := by
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
    Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one]
  linarith only [mul_le_mul_of_nonneg_left log_two_sides.1 (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

end Series

section Tests

open Real

def phase (p k : ℕ) := cos ((k:ℝ)*(Real.pi/2) - p*(Real.pi/2))

def wave (p : ℕ) (ξ : ℝ) (k : ℕ) (x : ℝ) :=
  ξ^k * cos (ξ*x + k*(Real.pi/2) - p*(Real.pi/2))

lemma wave_tower (p : ℕ) (ξ T : ℝ) : Tower (wave p ξ) T := by
  intro k x _
  have h := (((((hasDerivAt_id' x).const_mul ξ).add_const ((k:ℝ)*(Real.pi/2))).sub_const
    ((p:ℝ)*(Real.pi/2))).cos).const_mul (ξ^k)
  convert h using 1
  unfold wave
  rw [Nat.cast_succ, pow_succ,
    show ξ*x + ((k:ℝ)+1)*(Real.pi/2) - p*(Real.pi/2) =
      ξ*x + k*(Real.pi/2) - p*(Real.pi/2) + Real.pi/2 by ring, cos_add_pi_div_two]
  ring

lemma wave_read (p : ℕ) (ξ x : ℝ) : wave p ξ p x = ξ^p * cos (ξ*x) := by
  unfold wave
  rw [add_sub_cancel_right]

lemma exp_omega (w : Weight) {z : ℝ} (hz : 0 < z) (k : ℕ) :
    z^k ≤ exp (w.omegaFn z) * w.M k := by
  have hm := w.M_pos k
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (exp_pos _).ne' hm.ne',
    log_exp, log_pow]
  exact sub_le_iff_le_add.mp (w.omega_upper hz k)

lemma exp_integral (w : Weight) {z : ℝ} (hz : 0 < z) (k : ℕ) :
    z^k ≤ exp (w.K z) * w.L k := by
  rcases k.eq_zero_or_pos with hk|hk
  · subst k
    have h0 : w.L 0 = 1 := by simp [Weight.L,least]
    rw [pow_zero,h0,mul_one]
    exact one_le_exp (w.K_nonneg hz)
  have hm := w.L_pos k
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (exp_pos _).ne' hm.ne',
    log_exp, log_pow,add_comm]
  exact sub_le_iff_le_add.mp (w.dual_test hz hk)

/-- Two estimates for one operator T fixing jets. The columns are the
images of x^k/k!, the outputs those of the phase-shifted real waves.
The universal cutoff factor has been included in the radius r. -/
structure Tests (u v w : Weight) where
  a : ℝ
  r : ℝ
  c : ℝ
  d : ℝ
  B : ℝ
  apos : 0 < a
  cpos : 0 < c
  dpos : 0 < d
  dc : d ≤ c
  separation : 4096*c ≤ r
  Bpos : 0 < B
  uv : ∀ i, v.M i ≤ u.M i
  vw : ∀ i, w.M i ≤ v.M i
  col : ℕ → ℕ → ℝ → ℝ
  out : ℕ → ℝ → ℕ → ℝ → ℝ
  column : ∀ k j, ∀ x ∈ Icc (0:ℝ) 1,
    |col k j x| ≤ B*a^j*u.M j / (r^k*v.L k)
  realAxis : ∀ p ξ, 0 < ξ → Bounds v (out p ξ) 1 (B * exp (w.omegaFn (ξ/d))) c
  deriv : ∀ p ξ, 0 < ξ → Tower (out p ξ) 1
  zero : ∀ p ξ, 0 < ξ → ∀ j, out p ξ j 0 = wave p ξ j 0
  series : ∀ p ξ, 0 < ξ → ∀ j, ∀ x ∈ Icc (0:ℝ) 1,
    HasSum (fun k => (phase p k * col k j x)*ξ^k) (out p ξ j x)

namespace Tests
variable {u v w : Weight} (T : Tests u v w)

lemma rpos : 0 < T.r :=
  lt_of_lt_of_le (mul_pos (by norm_num) T.cpos) T.separation

lemma input {ξ : ℝ} (hξ : 0 < ξ) (p : ℕ) :
    Bounds v (wave p ξ) 1 (exp (w.omegaFn (ξ/T.d))) T.c := by
  intro j x _
  have hd := T.dpos
  have hx := exp_omega w (div_pos hξ hd) j
  have hv := w.M_pos j
  rw [div_pow,div_le_iff₀ (by positivity)] at hx
  unfold wave
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ξ^j)]
  apply (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
  apply hx.trans
  rw [mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le T.dc _)
    (exp_pos _).le) (T.vw j) hv.le (by have := T.cpos; positivity)

end Tests

end Tests

section Loss

open Real

theorem peak {u : Weight} {p : ℕ} {t a ξ : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hl : a*t ≤ ξ)
    (hp : u.omegaFn t = p*log t - log (u.M p)) :
    a^p * u.M p ≤ ξ^p * exp (-u.omegaFn t) := by
  have hm := u.M_pos p
  have hξ := (mul_pos ha ht).trans_le hl
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (pow_pos ha _).ne' hm.ne',
    log_mul (pow_pos hξ _).ne' (exp_pos _).ne',log_exp,log_pow,log_pow,hp]
  have he := log_le_log (mul_pos ha ht) hl
  rw [log_mul ha.ne' ht.ne'] at he
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg p)]

/-- Split the budget in the two error estimates. Constants are folded into
one logarithmic threshold, independent of frequency. -/
lemma axis_small {Z z B : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hl : z < 2*(n:ℝ)+2) (ha : 64*Z ≤ z) (hb : 0 < B)
    (hg : 8*log (4*B) ≤ n) :
    B * exp Z * (1/2:ℝ)^n < 1/2 := by
  have h4 := log_two_sides.1
  have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul hb.ne' (exp_pos _).ne', log_exp, log_pow, log_div one_ne_zero (by norm_num),
    log_one]
  rw [show 4*B=2*(2*B) by ring,log_mul (by norm_num) (by positivity),
    log_mul (by norm_num) hb.ne'] at hg
  linarith only [hl,ha,hg,hh,h4,mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)]

lemma poly_small {Z z B : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hl : z < 2*(n:ℝ)+2) (ha : 64*Z ≤ z) (hb : 0 < B)
    (hg : 8*log (4*B) ≤ n) :
    2 * B * exp (z+Z) * (1/2:ℝ)^(16*n) < 1/2 := by
  have h4 := log_two_sides.1
  have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (exp_pos _).ne', log_exp,log_mul (by norm_num) hb.ne', log_pow,
    log_div one_ne_zero (by norm_num),log_one,Nat.cast_mul]
  rw [show 4*B=2*(2*B) by ring,log_mul (by norm_num) (by positivity),
    log_mul (by norm_num) hb.ne'] at hg
  norm_num
  linarith only [hl,ha,hg,hh,h4,mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)]

end Loss

end MixedWhitney.Linear
