import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two-scale energy comparison. All frequency measures are finite, e.g.
Lebesgue measure restricted to a frequency window. Keeping them
unnormalized makes the cost of each frequency range explicit.
-/

noncomputable section
namespace FlagRecovery.Energy
open Set MeasureTheory Function Filter

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
variable {μ : Measure U} {ν : Measure V} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- In a low horizontal band, use the vertical slice estimate.
Everywhere else pay only the horizontal slice bound times the
saving from the second law. The vertical height appears once. -/
theorem split (F G : U → V → ℝ) (L : Set U) (hL : MeasurableSet L)
    (int : Integrable (uncurry F) (μ.prod ν))
    (pos : ∀ u v, 0 ≤ F u v) (gpos : ∀ u v, 0 ≤ G u v)
    {A B δ : ℝ} (hδ : 0 ≤ δ)
    (horizontal : ∀ v, (∫ u, F u v ∂μ) ≤ A)
    (vertical : ∀ u, (∫ v, F u v ∂ν) ≤ B)
    (low : ∀ u ∈ L, ∀ v, G u v ≤ 1)
    (high : ∀ u ∉ L, ∀ v, G u v ≤ δ) :
    (∫ u, ∫ v, F u v * G u v ∂ν ∂μ) ≤ μ.real L * B + δ * (ν.real univ * A) := by
  let f : U → ℝ := fun u => ∫ v, F u v ∂ν
  have i : Integrable f μ := int.integral_prod_left
  have j : Integrable (L.indicator (fun _ => B)) μ := (integrable_const _).indicator hL
  have total : (∫ u, f u ∂μ) ≤ ν.real univ * A := by
    calc
      _ = ∫ v, ∫ u, F u v ∂μ ∂ν := integral_integral_swap int
      _ ≤ ∫ _v, A ∂ν := integral_mono int.integral_prod_right (integrable_const _) horizontal
      _ = _ := by rw [integral_const, smul_eq_mul]
  have bound : (∫ u, ∫ v, F u v * G u v ∂ν ∂μ) ≤
      ∫ u, L.indicator (fun _ => B) u + δ * f u ∂μ := by
    refine integral_mono_of_nonneg ?_ (j.add (i.const_mul δ)) ?_
    · exact Eventually.of_forall (fun u => integral_nonneg (fun v => mul_nonneg (pos u v) (gpos u v)))
    filter_upwards [int.prod_right_ae] with u iu
    change Integrable (F u) ν at iu
    change (∫ v, F u v * G u v ∂ν) ≤ L.indicator (fun _ => B) u + δ * f u
    have nn : 0 ≤ᶠ[ae ν] fun v => F u v * G u v :=
      Eventually.of_forall (fun v => mul_nonneg (pos u v) (gpos u v))
    by_cases h : u ∈ L
    · rw [indicator_of_mem h]
      refine (integral_mono_of_nonneg nn iu ?_).trans ((vertical u).trans ?_)
      · exact Eventually.of_forall (fun v => mul_le_of_le_one_right (pos u v) (low u h v))
      · exact le_add_of_nonneg_right (mul_nonneg hδ (integral_nonneg (pos u)))
    · rw [indicator_of_notMem h, zero_add]
      refine (integral_mono_of_nonneg nn (iu.const_mul δ) ?_).trans ?_
      · exact Eventually.of_forall (fun v => by
          change F u v * G u v ≤ δ * F u v
          rw [mul_comm δ]
          exact mul_le_mul_of_nonneg_left (high u h v) (pos u v))
      · rw [integral_const_mul]
  rw [integral_add j (i.const_mul δ), integral_const_mul,
    integral_indicator_const _ hL, smul_eq_mul] at bound
  exact bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left total hδ))

/-- Pointwise oscillation is only needed off the tube. The tube may
depend on the other sample. No renormalization after deletion. -/
theorem pair_bound {Q : Type*} [MeasurableSpace Q] (π : Measure Q) [IsFiniteMeasure π]
    (sub : π.real univ ≤ 1) (K : Q → Q → ℝ) (tube : Q → Set Q)
    (mi : ∀ y, MeasurableSet (tube y))
    (int : Integrable (uncurry K) (π.prod π))
    {b c : ℝ} (bp : 0 ≤ b) (cp : 0 ≤ c)
    (small : ∀ y, π.real (tube y) ≤ b)
    (near : ∀ y x, x ∈ tube y → K y x ≤ 1)
    (far : ∀ y x, x ∉ tube y → K y x ≤ c) :
    (∫ y, ∫ x, K y x ∂π ∂π) ≤ b + c := by
  have main : (∫ y, ∫ x, K y x ∂π ∂π) ≤ ∫ _y, b + c ∂π := by
    refine integral_mono_ae int.integral_prod_left (integrable_const _) ?_
    filter_upwards [int.prod_right_ae] with y iy
    have a := (integrable_const (μ := π) (1 : ℝ)).indicator (mi y)
    have d : Integrable (fun _ => c) π := integrable_const _
    have h : (∫ x, K y x ∂π) ≤ ∫ x, (tube y).indicator (fun _ => (1 : ℝ)) x + c ∂π := by
      refine integral_mono iy (a.add d) ?_
      intro x
      dsimp only [uncurry_apply_pair, Pi.add_apply]
      by_cases hx : x ∈ tube y
      · rw [indicator_of_mem hx]
        exact (near y x hx).trans (le_add_of_nonneg_right cp)
      · rw [indicator_of_notMem hx, zero_add]
        exact far y x hx
    rw [integral_add a d, integral_indicator_const _ (mi y), smul_eq_mul, mul_one,
      integral_const, smul_eq_mul] at h
    exact h.trans (add_le_add (small y) (mul_le_of_le_one_left cp sub))
  rw [integral_const, smul_eq_mul] at main
  exact main.trans (mul_le_of_le_one_left (add_nonneg bp cp) sub)

end FlagRecovery.Energy
