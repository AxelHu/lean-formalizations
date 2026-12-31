import Ranks.Elimination
import Ranks.Local
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The derivative in every adapted basis -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Ranks
open LocalTest.Masked.Jets
open SharpProbe
open scoped Matrix.Norms.Operator

section Velocity

variable {d : ℕ} {Q R Y : Mat d}
    {a b : Fin (d+1) → ℝ} {t : ℝ}

lemma factor_deriv (a b : Fin (d+1) → ℝ) (j : Fin (d+1)) :
    HasDerivAt (fun t ↦ factor a b t j) (b j) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  have hg := (h.mul_const (b j)).div ((h.mul_const (partialSum a b j)).const_add 1) (by simp)
  simpa [factor] using hg

theorem move_deriv (Q R : Mat d) (i : Col d) :
    HasDerivAt (moves (vec Q i) (covec R i)) (data (change Q R i)) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  change HasDerivAt (fun t ↦ vec Q i (rowIndex j) *
    factor (vec Q i) (covec R i) t (colIndex j))
    (change Q R i (rowIndex j) (colIndex j)) 0
  rw [component]
  exact (factor_deriv _ _ _).const_mul _

lemma route_zero (Q R : Mat d) (i : Col d) : route Q R i 0 = 1 := by
  have h : moves (vec Q i) (covec R i) 0 = 0 := by
    funext j
    simp [moves,factor]
  rw [route,frame,h,map_zero,add_zero]

theorem route_deriv (Y Q R : Mat d) (i : Col d) :
    HasDerivAt (fun t ↦ Y * route Q R i t) (Y * lower d (data (change Q R i))) 0 := by
  have h := (lower d).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (move_deriv Q R i)
  exact (h.const_add 1).const_mul Y

variable {k : ℕ} {H : Mat d → Fin k → ℝ}

lemma lift_column (H : Mat d → Fin k → ℝ) (Y X : Mat d) :
    fderiv ℝ H Y (Y * lower d (data X)) =
      extend (tangent direction H Y) X := by
  change fderiv ℝ H Y (Y * (∑ i : Col d, data X i • direction i)) =
    ∑ i : Col d, data X i • fderiv ℝ H Y (Y * direction i)
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul]

theorem output_deriv (h : DifferentiableAt ℝ H Y) (Q R : Mat d) (i : Col d) :
    HasDerivAt (fun t ↦ H (Y * route Q R i t)) (mix Q R (tangent direction H Y) i) 0 := by
  have hy : HasFDerivAt H (fderiv ℝ H Y) (Y * route Q R i 0) := by
    rw [route_zero,mul_one]
    exact h.hasFDerivAt
  rw [mix,← lift_column]
  exact hy.comp_hasDerivAt 0 (route_deriv Y Q R i)

end Velocity

section Actual

variable {d k : ℕ}
variable {H : Mat d → Fin k → ℝ} {U : Set (Col d → ℝ)} {μ : Measure (Col d → ℝ)}
variable {Q R Y : Mat d} {γ : Col d → ℝ → Mat d}

def Paths (Y Q : Mat d) (γ : Col d → ℝ → Mat d) : Prop :=
  ∀ i, ∀ᶠ t : ℝ in 𝓝 0, Represents (Y * Q * (1 + t • direction i)) (γ i t)

def changes (H : Mat d → Fin k → ℝ) (γ : Col d → ℝ → Mat d) (i : Col d) :=
  deriv (fun t ↦ H (γ i t)) 0

theorem derivatives (hy : Y ∈ SharpProbe.cell d) (h : Pair Q R)
    (hH : DifferentiableAt ℝ H Y) (hg : Paths Y Q γ) :
    changes H γ = mix Q R (tangent direction H Y) := by
  funext i
  have he : (fun t ↦ H (γ i t)) =ᶠ[𝓝 0] (fun t ↦ H (Y * route Q R i t)) :=
    (same_path hy h i (hg i)).mono fun t ht ↦ congrArg H ht
  exact ((output_deriv hH Q R i).congr_of_eventuallyEq he).deriv

/-- Exact quantifiers for the statements intrinsic to the adapted
frame. Non-accessible ranks are deliberately not compared. -/
structure Intrinsic (H : Mat d → Fin k → ℝ) (U : Set (Col d → ℝ)) (x : Col d → ℝ) : Prop where
  base : Matches H (familyOn H U) x
  paths : ∀ Q R, Pair Q R → ∃ γ, Paths (frame x) Q γ
  rank : ∀ Q R, Pair Q R → ∀ γ, Paths (frame x) Q γ →
    ∀ T, Accessible T → localRank H U T = Columns.rk (changes H γ) T
  read : ∀ Q R, Pair Q R → ∀ γ, Paths (frame x) Q γ →
    ∀ (s : Spectrum d) (z : Allowance),
      value s.cost (familyOn H U) z = value s.cost (Strong (changes H γ)) z

theorem intrinsic {x : Col d → ℝ} (hm : Matches H (familyOn H U) x)
    (hh : DifferentiableAt ℝ H (frame x)) : Intrinsic H U x := by
  refine ⟨hm,?_,?_,?_⟩
  · intro Q R ht
    exact ⟨fun i t ↦ frame x * route Q R i t,represents_step (frame_mem x) ht⟩
  · intro Q R ht γ hg T hT
    rw [derivatives (frame_mem x) ht hh hg,mix_rank _ ht hT]
    exact congrFun hm.rank T
  intro Q R ht γ hg s z
  rw [derivatives (frame_mem x) ht hh hg,mix_value _ ht]
  exact hm.read s z

theorem intrinsic_ae (hμ : AnalyticNull μ U) (h : onChart H U) :
    ∀ᵐ x ∂μ, x ∈ U → Intrinsic H U x := by
  filter_upwards [ae_matches hμ h] with x hx
  exact fun hu ↦ intrinsic (hx hu) (h x hu).differentiableAt

end Actual

end LocalTest.Masked.Ranks
end
