import FWPairing
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Finset
namespace FiniteWhitney

variable {D H : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)] [∀ n, NormedSpace ℝ (F n)]

/-- A single finite truncation suffices for a whole finite-dimensional
space of demands. In particular U need not be injective. -/
theorem uniform_finite_witness (U : D →ₗ[ℝ] H)
    (T : ∀ n, D →ₗ[ℝ] F n)
    (hm : ∀ x : D, Monotone (fun n => ‖T n x‖))
    (hl : ∀ x : D, IsLUB (Set.range fun n => ‖T n x‖) ‖U x‖)
    {c : ℝ} (hc : c < 1) (N : ℕ) :
    ∃ n ≥ N, ∀ x : D, c * ‖U x‖ ≤ ‖T n x‖ := by
  have hs : Function.Surjective U.rangeRestrict := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨A,hA⟩ := U.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  have ha (y : LinearMap.range U) : U (A y) = (y : H) :=
    congrArg Subtype.val (LinearMap.congr_fun hA y)
  have ht (n : ℕ) (x y : D) (he : U x = U y) : T n x = T n y := by
    have hh : ‖T n (x-y)‖ ≤ ‖U (x-y)‖ := (hl (x-y)).1 ⟨n,rfl⟩
    rw [map_sub, map_sub, he, sub_self, norm_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  letI : FiniteDimensional ℝ (LinearMap.range U) := U.finiteDimensional_range
  letI := FiniteDimensional.proper_real (LinearMap.range U)
  let B (n : ℕ) : Set (LinearMap.range U) := {y | c < ‖T n (A y)‖}
  have hb (n : ℕ) : IsOpen (B n) :=
    isOpen_lt continuous_const ((T n).comp A).continuous_of_finiteDimensional.norm
  have hd : Directed (· ⊆ ·) B := by
    intro i j
    exact ⟨max i j, fun y hy => lt_of_lt_of_le hy (hm (A y) (le_max_left _ _)),
      fun y hy => lt_of_lt_of_le hy (hm (A y) (le_max_right _ _))⟩
  have hu : Metric.sphere (0 : LinearMap.range U) 1 ⊆ ⋃ n, B n := by
    intro y hy
    erw [Metric.mem_sphere, dist_zero_right] at hy
    have hl' := hl (A y)
    rw [ha, show ‖(y : H)‖ = 1 from hy] at hl'
    obtain ⟨_,⟨n,rfl⟩,hn,_⟩ := hl'.exists_between hc
    exact Set.mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨i,hi⟩ := (isCompact_sphere _ _).elim_directed_cover B hb hu hd
  refine ⟨max i N, le_max_right _ _, fun x => ?_⟩
  apply le_trans _ (hm x (le_max_left i N))
  by_cases hx : U x = 0
  · rw [hx, norm_zero, mul_zero]
    exact norm_nonneg _
  have hp := norm_pos_iff.mpr hx
  let y := U.rangeRestrict x
  have he : ‖y‖ = ‖U x‖ := rfl
  have hz : ‖U x‖⁻¹ • y ∈ Metric.sphere (0 : LinearMap.range U) 1 := by
    erw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      he, inv_mul_cancel₀ hp.ne']
  have hw : c < ‖T i (A (‖U x‖⁻¹ • y))‖ := hi hz
  rw [map_smul, map_smul, ht i _ x (ha y), norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_eq_div] at hw
  exact ((lt_div_iff₀ hp).mp hw).le

end FiniteWhitney
