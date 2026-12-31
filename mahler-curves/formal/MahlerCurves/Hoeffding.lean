import MahlerCurves.Information
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! The only moment estimate needed for one letter. Tilt a law supported
in a given interval. Its tilted second moment about the midpoint is
uniformly at most the squared radius. -/

noncomputable section
namespace MahlerCurves
open Real Finset
open scoped Classical
variable {Ω α β γ : Type*} [Fintype Ω]

def mg (p x : Ω → ℝ) (t : ℝ) := ∑ i, p i * exp (t*x i)

theorem mg_diff (p x : Ω → ℝ) (t : ℝ) :
    HasDerivAt (mg p x) (mg (fun i => p i*x i) x t) t := by
  let f := fun i (u : ℝ) => p i * exp (u*x i)
  have hf (i : Ω) (_ : i ∈ univ) :
      HasDerivAt (f i) (p i*x i*exp (t*x i)) t := by
    simpa [f,mul_assoc,mul_comm,mul_left_comm] using
      (((hasDerivAt_id' t).mul_const (x i)).exp.const_mul (p i))
  have he : mg p x = ∑ i, f i := by ext u; simp [mg,f]
  rw [he]
  exact HasDerivAt.sum hf

theorem quadratic_upper {B A D : ℝ → ℝ} {c : ℝ} (hp : ∀ t, 0 < B t) (hb : B 0 = 1)
    (h₁ : ∀ t, HasDerivAt B (A t) t) (h₂ : ∀ t, HasDerivAt A (D t) t)
    (h : ∀ t, D t ≤ c * B t) : log (B 1) ≤ A 0 + c / 2 := by
  have hu : Monotone (fun t => c * t - A t / B t) := by
    have hd (t : ℝ) := ((hasDerivAt_id' t).const_mul c).sub ((h₂ t).div (h₁ t) (hp t).ne')
    apply monotone_of_hasDerivAt_nonneg hd
    intro t
    change 0 ≤ c * 1 - (D t * B t - A t * A t) / (B t)^2
    rw [sub_nonneg,mul_one,div_le_iff₀ (pow_pos (hp t) 2)]
    nlinarith [mul_le_mul_of_nonneg_right (h t) (hp t).le, sq_nonneg (A t)]
  let v := fun t => A 0 * t + c/2 * t^2 - log (B t)
  have dv (t : ℝ) : HasDerivAt v (A 0 + c * t - A t / B t) t := by
    have hh := (((hasDerivAt_id' t).const_mul (A 0)).add
      (((hasDerivAt_id' t).pow 2).const_mul (c/2))).sub ((h₁ t).log (hp t).ne')
    convert hh using 1
    norm_num
    ring
  have hv : MonotoneOn v (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => A 0 + c*t - A t/B t)
      (convex_Ici _) (fun t _ => (dv t).continuousAt.continuousWithinAt)
      (fun t _ => (dv t).hasDerivWithinAt)
    intro t ht
    have hh := hu (show 0 ≤ t from interior_subset ht)
    simp only [hb,div_one,mul_zero] at hh
    linarith
  have h0 := hv (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp [v,hb] at h0
  linarith

theorem Law.hoeffding {p : Ω → ℝ} (hp : Law p) (x : Ω → ℝ) {c : ℝ}
    (h : ∀ i, (x i)^2 ≤ c) :
    ∑ i, p i * exp ((∑ j, p j*x j) - x i) ≤ exp (c/2) := by
  let y := fun i => -x i
  let f := fun i => p i * y i
  let g := fun i => f i * y i
  have hb : mg p y 0 = 1 := by simp [mg,hp.total]
  have he : mg f y 0 = -(∑ j, p j*x j) := by simp [mg,f,y]
  have hpos (t : ℝ) : 0 < mg p y t := by
    have hp' : 0 < ∑ i, p i := hp.total.symm ▸ zero_lt_one
    have hx : ∃ i ∈ univ, 0 < p i := by
      by_contra! hz
      exact hp'.not_ge (sum_nonpos hz)
    obtain ⟨i,hi,hpi⟩ := hx
    exact sum_pos' (fun j _ => mul_nonneg (hp.nn j) (exp_pos _).le)
      ⟨i,hi,mul_pos hpi (exp_pos _)⟩
  have hbc (t : ℝ) : mg g y t ≤ c * mg p y t := by
    unfold mg
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    have ht : g i ≤ c * p i := by
      unfold g f y
      nlinarith [mul_le_mul_of_nonneg_left (h i) (hp.nn i)]
    rw [← mul_assoc c]
    exact mul_le_mul_of_nonneg_right ht (exp_pos _).le
  have hh := quadratic_upper hpos hb (mg_diff p y) (mg_diff f y) hbc
  rw [he] at hh
  have hz : ∑ i, p i * exp ((∑ j, p j*x j) - x i) =
      exp (∑ j, p j*x j) * mg p y 1 := by
    simp only [mg,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sub_eq_add_neg,exp_add,one_mul]
    unfold y
    ring
  rw [hz,← log_le_log_iff (mul_pos (exp_pos _) (hpos 1)) (exp_pos _),
    log_mul (exp_pos _).ne' (hpos 1).ne',log_exp,log_exp]
  linarith

end MahlerCurves
