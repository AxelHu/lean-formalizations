import MahlerCurves.Project

/-! Exact external input, isolated as a proposition rather than an axiom.
Letwin--Reis--Rothvoss, Corollary 4.4, (4.6), at s² = 4π/b for the
lattice L divided by √b in its own span, restricted to a finite set. -/

noncomputable section
namespace MahlerCurves
open Real Filter
open scoped Topology Polynomial
variable {n : ℕ} {a t b : ℝ}

def base (b : ℝ) := 1 - exp (-b / (8 * π * exp 1))

def LatticeInput : Prop :=
  ∀ (n : ℕ) (b : ℝ), 0 < b → ∀ L : Submodule ℤ (Plane n), StableAt b L →
    ∀ F : Finset (Plane n), (∀ v ∈ F, v ∈ L) →
      ∑ v ∈ F, exp (-(‖v‖^2) / 4) ≤ (base b ^ rk L)⁻¹

def cost (b : ℝ) := -2 * log (base b)

theorem base_pos (h : 0 < b) : 0 < base b :=
  sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos h) (by positivity)))

theorem cost_continuous (h : 0 < b) : ContinuousAt cost b := by
  have hb : ContinuousAt base b := by unfold base; fun_prop
  exact continuousAt_const.mul (hb.log (base_pos h).ne')

theorem cost_limit : Tendsto cost atTop (𝓝 0) := by
  have hh : Tendsto (fun b : ℝ => -b / (8 * π * exp 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const (by positivity)
  have he : Tendsto base atTop (𝓝 1) := by
    simpa only [sub_zero,base,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp hh).const_sub (1:ℝ)
  simpa only [log_one,mul_zero,cost] using (he.log one_ne_zero).const_mul (-2)

theorem LatticeInput.ceiling (hi : LatticeInput) (hb : 0 < b)
    (L : Submodule ℤ (Plane n)) (hL : StableAt b L)
    (F : Finset (Plane n)) (hF : ∀ v ∈ F, v ∈ L) :
    ∑ v ∈ F, exp (-(‖v‖^2) / 4) ≤ exp ((n:ℝ) * cost b) := by
  have hp := base_pos hb
  have hneg : log (base b) ≤ 0 := log_nonpos hp.le
    (sub_le_self _ (exp_pos _).le)
  letI := hL.discrete
  have hr : (rk L:ℝ) ≤ n + (n:ℝ) := by exact_mod_cast plane_rank L
  refine (hi n b hb L hL F hF).trans ?_
  rw [← log_le_log_iff (inv_pos.mpr (pow_pos hp _)) (exp_pos _),log_inv,
    log_pow,log_exp,cost]
  nlinarith [mul_le_mul_of_nonpos_right hr hneg]

end MahlerCurves
