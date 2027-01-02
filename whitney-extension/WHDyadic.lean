import WHCharges

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

/-- A finite dyadic average. This avoids any exchange of an infinite sum
    with a supremum during diagonal selection. -/
def avg (F : ℝ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, F (2^j*t) * (1/2:ℝ)^(j+1)

lemma avg_succ (F : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    avg F t (n+1) = avg F t n + F (2^n*t) * (1/2:ℝ)^(n+1) :=
  sum_range_succ _ _

lemma telescope_upper {F G : ℝ → ℝ}
    (h : ∀ x, 0 < x → F x ≤ 2*G x - G (2*x))
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    avg F t n + G (2^n*t) * (1/2:ℝ)^n ≤ G t := by
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_right (h (2^n*t) (by positivity))
      (show (0:ℝ) ≤ (1/2:ℝ)^n by positivity)
    rw [avg_succ, pow_succ (2:ℝ), pow_succ (1/2:ℝ),
      show (2:ℝ)^n*2*t = 2*(2^n*t) by ring]
    linarith only [ih, h1]

lemma telescope_lower {F G : ℝ → ℝ}
    (h : ∀ x, 0 < x → 2*G x - G (2*x) ≤ F (2*x))
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    G t ≤ avg F (2*t) n + G (2^n*t) * (1/2:ℝ)^n := by
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_right (h (2^n*t) (by positivity))
      (show (0:ℝ) ≤ (1/2:ℝ)^n by positivity)
    rw [avg_succ, pow_succ (2:ℝ), pow_succ (1/2:ℝ),
      show (2:ℝ)^n*2*t = 2*(2^n*t) by ring,
      show (2:ℝ)^n*(2*t) = 2*(2^n*t) by ring]
    linarith only [ih, h1]

lemma telescope_limit {F G : ℝ → ℝ} {B D t : ℝ} (ht : 0 < t)
    (h : ∀ x, 0 < x → 2*G x - G (2*x) ≤ F (2*x))
    (hstep : ∀ x, 0 < x → G (2*x) ≤ G x + D)
    (hB : ∀ n, avg F (2*t) n ≤ B) : G t ≤ B := by
  have hinc (n : ℕ) : G (2^n*t) ≤ G t + n*D := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, Nat.cast_succ]
      linarith [hstep (2^n*t) (by positivity)]
  have hg := (summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)).tendsto_atTop_zero
  have hg' := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => B + (G t + n*D) * (1/2:ℝ)^n) atTop (𝓝 B) := by
    have ha := ((hg'.const_mul (G t)).add (hg.mul_const D)).const_add B
    simp only [pow_one, mul_zero, zero_mul, add_zero] at ha
    convert ha using 1
    ext
    ring
  apply ge_of_tendsto hlim
  exact Eventually.of_forall fun n =>
    (telescope_lower h ht n).trans
      (add_le_add (hB n) (mul_le_mul_of_nonneg_right (hinc n) (by positivity)))

namespace Weight
variable (w : Weight)

theorem avg_le_K {t : ℝ} (ht : 0 < t) (n : ℕ) :
    avg w.omegaFn t n ≤ w.K t := by
  have ht' := telescope_upper (G := w.K) (F := w.omegaFn)
    (fun _ hx => (w.K_jump hx).1) ht n
  exact (le_add_of_nonneg_right
    (mul_nonneg (w.K_nonneg (by positivity : 0 < (2:ℝ)^n*t)) (by positivity))).trans ht'

lemma avg_summable {t : ℝ} (ht : 0 < t) :
    Summable fun j : ℕ => w.omegaFn (2^j*t) * (1/2:ℝ)^(j+1) :=
  summable_of_sum_range_le (fun _ => mul_nonneg (w.omega_nonneg _) (by positivity))
    (w.avg_le_K ht)

end Weight

end MixedWhitney
