import WHIntegral

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real
namespace BMT

/-- Only the positive half-line is used. Neither log-convexity nor
    concavity is needed for the sufficient coefficient estimates. -/
structure Gauge where
  F : ℝ → ℝ
  nonneg : ∀ x, 0 < x → 0 ≤ F x
  one : F 1 = 0
  mono : MonotoneOn F (Set.Ioi 0)
  doubling : ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop, F (2*x) ≤ D * F x
  growth : ∀ a : ℝ, 0 < a → ∀ᶠ x : ℝ in atTop, log x ≤ a * F x

namespace Gauge
variable (g : Gauge)

lemma double_all : ∃ D : ℝ, 0 < D ∧ ∀ x, 0 < x → g.F (2*x) ≤ D*(1+g.F x) := by
  obtain ⟨d,hd,h⟩ := g.doubling
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  let r := max T 1
  have hr : 0 < r := one_pos.trans_le (le_max_right _ _)
  have hF := g.nonneg (2*r) (by positivity)
  refine ⟨d + g.F (2*r),by positivity,?_⟩
  intro x hx
  have hx' := g.nonneg x hx
  rcases le_or_gt r x with hrx|hrx
  · apply (hT x ((le_max_left _ _).trans hrx)).trans
    exact mul_le_mul (le_add_of_nonneg_right hF) (le_add_of_nonneg_left one_pos.le)
      hx' (by positivity)
  refine (g.mono (show 0 < 2*x by positivity) (show 0 < 2*r by positivity)
    (by gcongr)).trans ?_
  exact (le_add_of_nonneg_left hd.le).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hx'))

theorem dilate {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ x, 0 < x → g.F (a*x) ≤ D*(1+g.F x) := by
  obtain ⟨D,hD,h⟩ := g.double_all
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℝ) < 2)
  refine ⟨(1+D)^m, by positivity,?_⟩
  intro x hx
  have step (j : ℕ) : 1 + g.F (2^j*x) ≤ (1+D)^j*(1+g.F x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := h (2^j*x) (by positivity)
      have h2 := g.nonneg (2^j*x) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left ih (show (0:ℝ) ≤ 1+D by positivity)
      rw [pow_succ', mul_assoc, pow_succ' (1+D), mul_assoc (1+D)]
      linarith only [h1,h2,h3]
  exact (g.mono (mul_pos ha hx) (show 0 < 2^m*x by positivity)
    (mul_le_mul_of_nonneg_right hm.le hx.le)).trans
    ((le_add_of_nonneg_left one_pos.le).trans (step m))

/-- b = 1/ρ in the notation of the paper. -/
def power (b : ℝ) (hb : 0 < b) : Majorant where
  F := fun x => b*g.F x
  nonneg := fun x hx => mul_nonneg hb.le (g.nonneg x hx)
  one := by rw [g.one, mul_zero]
  finite := by
    intro j
    obtain ⟨T,hT⟩ := eventually_atTop.mp (g.growth (b/(j+1)) (by positivity))
    let r := max T 1
    have hr : 1 ≤ r := le_max_right _ _
    have hc := log_nonneg hr
    refine ⟨j * log r,?_⟩
    intro x hx
    have hf := mul_nonneg hb.le (g.nonneg x hx)
    rcases le_or_gt x r with h|h
    · exact (sub_le_self _ hf).trans (mul_le_mul_of_nonneg_left
        (log_le_log hx h) (Nat.cast_nonneg _))
    have hl := log_nonneg (hr.trans h.le)
    have h0 := hT x ((le_max_left _ _).trans h.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h0
    exact (show j * log x - b*g.F x ≤ 0 by linarith only [h0,hl]).trans
      (by positivity)

def seq (b : ℝ) (j : ℕ) : ℝ :=
  exp (sSup ((fun x : ℝ => j * log x - b*g.F x) '' (Set.Ioi 0)))

lemma seq_eq {b : ℝ} (hb : 0 < b) (j : ℕ) :
    g.seq b j = exp ((g.power b hb).coeff j) := rfl

lemma seq_pos (b : ℝ) (j : ℕ) : 0 < g.seq b j := exp_pos _

lemma seq_zero {b : ℝ} (hb : 0 < b) : g.seq b 0 = 1 := by
  rw [g.seq_eq hb, Majorant.coeff_zero, exp_zero]

lemma seq_anti {b d : ℝ} (hb : 0 < b) (hbd : b ≤ d) (j : ℕ) :
    g.seq d j ≤ g.seq b j := by
  rw [g.seq_eq (hb.trans_le hbd), g.seq_eq hb, exp_le_exp]
  apply Majorant.coeff_le
  intro x hx
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hbd (g.nonneg x hx)) _).trans
    ((g.power b hb).le_coeff hx j)

end Gauge
end BMT

end MixedWhitney
