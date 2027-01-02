import TSCancel

noncomputable section
open Finset
namespace ThinSums

variable {ι κ V : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

def total (κ : Type*) [Fintype κ] : (κ → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c x := by simp [mul_sum]

def change (c : ℝ) (g : ℝ → ℝ) (x : κ → ℝ) (i : κ) := x i + c * g (x i)

omit [DecidableEq κ] in
lemma total_change (c : ℝ) (g : ℝ → ℝ) (x : κ → ℝ) :
    total κ (change c g x) = readSum c g x := rfl

/-- The block index is chosen before the ramp and the tuning parameter.
    Its contribution to the first-order image is bounded by the mismatch
    of the parameters and the approximation errors. -/
theorem square_cancellation [Nonempty ι] [FiniteDimensional ℝ V]
    {A : ι → (κ → ℝ) →ₗ[ℝ] V} {p : κ → ℝ}
    (hf : FullColumns A (total κ)) (hp : total κ p = 1)
    (hv : Module.finrank ℝ V = Fintype.card ι) :
    ∃ i, ∀ {c₀ δ a s E : ℝ} {l h : κ} {u v x y b : κ → ℝ} {g : ℝ → ℝ},
      c₀ ≠ 0 → δ ≠ 0 → RampStep a (1 / (c₀ * δ)) s l h u v →
      NearRamp g a δ E b x u → NearRamp g a δ E b y v →
      ∀ c : ℝ, ‖A i (change c g y - change c g x)‖ ≤
        (|1 - c / c₀| * |s| + 2 * rampCost (Fintype.card κ) δ c E) * ‖A i p‖ := by
  obtain ⟨i, hi⟩ := some_last_block hf hp hv
  refine ⟨i, ?_⟩
  intro c₀ δ a s E l h u v x y b g hc hd hrs hx hy c
  have hb := cancellation hc hd hrs hx hy c
  rw [hi, map_sub, total_change, total_change, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have ha := abs_sub_le (readSum c g y - readSum c g x) ((1 - c / c₀)*s) 0
  rw [sub_zero, sub_zero, abs_mul] at ha
  linarith

end ThinSums
