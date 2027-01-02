import TSRamp

noncomputable section
open Finset
namespace ThinSums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {a δ c E : ℝ} {u v x y b : ι → ℝ} {g : ℝ → ℝ}

/-- The offset b may vary from coordinate to coordinate but is shared
    by the two endpoints in a cylinder. -/
def NearRamp (g : ℝ → ℝ) (a δ E : ℝ) (b x u : ι → ℝ) : Prop :=
  ∀ i, |x i - u i| ≤ E ∧ |g (x i) - b i - δ * ramp a (x i)| ≤ E

def rampCost (k : ℕ) (δ c E : ℝ) := k * (E + |c| * (E + |δ| * E))

omit [DecidableEq ι] in
lemma NearRamp.error (h : NearRamp g a δ E b x u) (c : ℝ) :
    |readSum c g x - readSum (c * δ) (ramp a) u - c * ∑ i, b i|
      ≤ rampCost (Fintype.card ι) δ c E := by
  unfold readSum rampCost
  rw [← sum_sub_distrib, Finset.mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← card_univ, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i _
  obtain ⟨hx, hg⟩ := h i
  have hr := (ramp_lipschitz a (x i) (u i)).trans hx
  rw [show x i + c * g (x i) - (u i + c * δ * ramp a (u i)) - c * b i =
    (x i - u i) + c * ((g (x i) - b i - δ * ramp a (x i)) +
      δ * (ramp a (x i) - ramp a (u i))) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  refine add_le_add hx (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add hg (mul_le_mul_of_nonneg_left hr (abs_nonneg _))

/-- Only the approximation errors enter the remainder, independently
    of the large tuning velocity. -/
theorem cancellation {c₀ s : ℝ} {l h : ι}
    (hc : c₀ ≠ 0) (hd : δ ≠ 0)
    (step : RampStep a (1 / (c₀ * δ)) s l h u v)
    (hx : NearRamp g a δ E b x u) (hy : NearRamp g a δ E b y v) (c : ℝ) :
    |readSum c g y - readSum c g x - (1 - c / c₀) * s|
      ≤ 2 * rampCost (Fintype.card ι) δ c E := by
  have hid := step.identity (c*δ)
  rw [show c * δ * (1 / (c₀ * δ)) = c / c₀ by field_simp] at hid
  rw [← hid]
  have ht := abs_le.mp (hx.error c)
  have ht' := abs_le.mp (hy.error c)
  rw [abs_le]
  constructor <;> linarith

end ThinSums
