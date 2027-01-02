import WHFromAvg

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real

/-- Logarithmic growth function with all discrete conjugates finite. -/
structure Majorant where
  F : ℝ → ℝ
  nonneg : ∀ x, 0 < x → 0 ≤ F x
  one : F 1 = 0
  finite : ∀ j : ℕ, ∃ C, ∀ x, 0 < x → j * log x - F x ≤ C

namespace Majorant
variable (g : Majorant)

def coeff (j : ℕ) : ℝ :=
  sSup ((fun x => j * log x - g.F x) '' (Ioi 0))

def quot (i : ℕ) : ℝ := exp (g.coeff (i+1) - g.coeff i)

lemma coeff_le {j : ℕ} {C : ℝ} (h : ∀ x, 0 < x → j * log x - g.F x ≤ C) :
    g.coeff j ≤ C := by
  apply csSup_le (Set.Nonempty.image _ ⟨1,by simp⟩)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

lemma le_coeff {x : ℝ} (hx : 0 < x) (j : ℕ) :
    j * log x - g.F x ≤ g.coeff j := by
  obtain ⟨C,h⟩ := g.finite j
  apply le_csSup _ (Set.mem_image_of_mem _ hx)
  exact ⟨C,by rintro _ ⟨y,hy,rfl⟩; exact h y hy⟩

lemma coeff_zero : g.coeff 0 = 0 := by
  refine le_antisymm (g.coeff_le fun x hx => ?_) ?_
  · simpa using g.nonneg x hx
  simpa [g.one] using g.le_coeff (by norm_num : (0:ℝ)<1) 0

lemma quot_pos (i : ℕ) : 0 < g.quot i := exp_pos _

lemma quot_mono : Monotone g.quot := by
  apply monotone_nat_of_le_succ
  intro i
  have h : g.coeff (i+1) ≤ (g.coeff i + g.coeff (i+1+1))/2 := by
    apply g.coeff_le
    intro x hx
    have ha := g.le_coeff hx i
    have hb := g.le_coeff hx (i+1+1)
    simp only [Nat.cast_succ] at hb ⊢
    linarith only [ha,hb]
  rw [quot, quot, exp_le_exp]
  linarith

lemma log_prod_quot (j : ℕ) : log (∏ i ∈ range j, g.quot i) = g.coeff j := by
  induction j with
  | zero => simp [g.coeff_zero]
  | succ j ih =>
    have hp := prod_pos (s := range j) (fun i _ => g.quot_pos i)
    rw [prod_range_succ, log_mul hp.ne' (g.quot_pos _).ne', ih, quot, log_exp]
    ring

lemma majorizes (x : ℝ) (hx : 0 < x) (j : ℕ) :
    j * log x - log (∏ i ∈ range j, g.quot i) ≤ g.F x := by
  rw [g.log_prod_quot]
  linarith only [g.le_coeff hx j]

def toWeight {C : ℝ} (hC : ∀ n, avg g.F 2 n ≤ C) : Weight where
  u := g.quot
  positive := g.quot_pos
  mono := g.quot_mono
  summable := summable_of_avg g.quot_pos g.quot_mono g.majorizes hC

lemma toWeight_cost {C : ℝ} (hC : ∀ n, avg g.F 2 n ≤ C)
    {t B : ℝ} (ht : 0 < t) (hB : ∀ n, avg g.F t n ≤ B) :
    (g.toWeight hC).K (t/2) ≤ B := by
  apply (g.toWeight hC).K_le_of_avg (F := g.F) g.majorizes (by positivity)
  rwa [show 2*(t/2) = t by ring]

lemma toWeight_le {C : ℝ} (hC : ∀ n, avg g.F 2 n ≤ C)
    {v : Weight} {b c : ℝ} (hb : 0 < b)
    (h : ∀ x, 0 < x → v.omegaFn (b*x) - c ≤ g.F x) (j : ℕ) :
    (g.toWeight hC).M j ≤ exp c * (1/b)^j * v.M j := by
  have hv := v.M_pos j
  rw [← log_le_log_iff ((g.toWeight hC).M_pos j) (by positivity),
    log_mul (by positivity) hv.ne', log_mul (exp_pos _).ne' (by positivity),
    log_exp, log_pow, log_div one_ne_zero hb.ne', log_one]
  change log (∏ i ∈ range j, g.quot i) ≤ _
  rw [log_prod_quot]
  apply g.coeff_le
  intro x hx
  have hs := v.omega_upper (mul_pos hb hx) j
  rw [log_mul hb.ne' hx.ne'] at hs
  linarith only [hs,h x hx]

end Majorant

end MixedWhitney
