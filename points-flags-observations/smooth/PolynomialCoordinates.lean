import OpenWitness

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set Metric MvPolynomial
open scoped Topology

/-! Bounded-degree polynomials have a compact set of directions, and
evaluation against that set is jointly continuous. -/

variable {ν : Type} [Finite ν] {m : ℕ}

abbrev Space (ν : Type) (m : ℕ) := restrictTotalDegree ν ℝ m
abbrev Weights (ν : Type) (m : ℕ) := Fin (Module.finrank ℝ (Space ν m)) → ℝ

def polyMap (ν : Type) [Finite ν] (m : ℕ) : Weights ν m ≃ₗ[ℝ] Space ν m :=
  (Module.finBasis ℝ (Space ν m)).equivFun.symm

def polynomial (v : Weights ν m) : MvPolynomial ν ℝ := polyMap ν m v

omit [Finite ν] in
theorem eval_scale (c : ℝ) (Q : MvPolynomial ν ℝ) (y : ν → ℝ) :
    eval y (c • Q) = c * eval y Q := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C]

theorem polynomial_sum (v : Weights ν m) :
    polynomial v = ∑ i, v i • (Module.finBasis ℝ (Space ν m) i).val := by
  rw [polynomial, polyMap, Module.Basis.equivFun_symm_apply]
  simp

theorem eval_continuous :
    Continuous fun p : Weights ν m × (ν → ℝ) => eval p.2 (polynomial p.1) := by
  simp only [polynomial_sum, map_sum, eval_scale]
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul
      ((MvPolynomial.continuous_eval _).comp continuous_snd)

theorem unit_data (v : Weights ν m) (hv : v ∈ sphere (0 : Weights ν m) 1) :
    (polynomial v).totalDegree ≤ m ∧ polynomial v ≠ 0 := by
  refine ⟨(mem_restrictTotalDegree ν m _).mp (polyMap ν m v).property, ?_⟩
  intro h
  have hz : polyMap ν m v = 0 := Subtype.ext h
  have H : v = 0 := (polyMap ν m).injective (hz.trans (map_zero _).symm)
  simp [H] at hv

theorem normalize_polynomial (P : MvPolynomial ν ℝ) (hd : P.totalDegree ≤ m)
    (hp : P ≠ 0) :
    ∃ v ∈ sphere (0 : Weights ν m) 1, ∃ c : ℝ, 0 < c ∧
        ∀ y, eval y (polynomial v) = c * eval y P := by
  let u : Space ν m := ⟨P,(mem_restrictTotalDegree ν m _).mpr hd⟩
  let w := (polyMap ν m).symm u
  have he : polyMap ν m w = u := (polyMap ν m).apply_symm_apply u
  have hn : w ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact hp (congrArg Subtype.val he.symm)
  have hc := inv_pos.mpr (norm_pos_iff.mpr hn)
  refine ⟨‖w‖⁻¹ • w, ?_, ‖w‖⁻¹, hc, ?_⟩
  · simp [norm_smul, hn]
  intro y
  unfold polynomial
  rw [map_smul, he]
  exact eval_scale _ P y

theorem anchor_bound [Fintype ν] (m : ℕ) (K : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ v ∈ sphere (0 : Weights ν m) 1,
      ∀ y : ν → ℝ, ‖y‖ ≤ K → |eval y (polynomial v)| ≤ L := by
  obtain ⟨B, hB⟩ := ((isCompact_sphere (0 : Weights ν m) 1).prod
    (isCompact_closedBall (0 : ν → ℝ) K)).exists_bound_of_continuousOn
      eval_continuous.continuousOn
  refine ⟨max 1 B, le_max_left _ _, fun v hv y hy => ?_⟩
  have hy' : y ∈ closedBall (0 : ν → ℝ) K := by simpa using hy
  exact (Real.norm_eq_abs _).symm.le.trans ((hB (v,y) ⟨hv,hy'⟩).trans (le_max_right _ _))

end FlagRecovery.Smooth
