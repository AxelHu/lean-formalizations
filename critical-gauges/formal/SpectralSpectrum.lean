import SpectralMoment

/-! Literal, ordered log singular values. Every initial sum is a
log norm on alternating forms. The full sum is additive along
products without a martingale or limiting argument. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

open Module
variable {I : Type} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : I → E →L[ℝ] E} {k d : ℕ}

def logs (d : ℕ) (B : E →L[ℝ] E) (i : Fin d) := Real.log (B.toLinearMap.singularValues i)

theorem log_volume (rank : finrank ℝ E = d) {B : E →L[ℝ] E}
    (inj : Function.Injective B) (hk : k ≤ d) :
    row (logs d B) k = Real.log ‖pull k B‖ := by
  have pos := B.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp inj
  rw [euclidean_volume inj (hk.trans rank.ge),singularProduct,Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [entry,dif_pos ((Finset.mem_range.mp hi).trans_le hk)]
    rfl
  intro i hi
  exact (pos i ((Finset.mem_range.mp hi).trans_le (hk.trans rank.ge))).ne'

theorem log_det_prefix (inj : ∀ i, Function.Injective (T i)) (s : ℕ → I) (n : ℕ) :
    Real.log |(prefixMap T s n).det| =
      ∑ i ∈ Finset.range n, Real.log (detAbs T (s i)) := by
  induction n with
  | zero =>
    rw [prefix_zero,show (1 : E →L[ℝ] E).det = 1 from
      map_one (LinearMap.det : (E →ₗ[ℝ] E) →* ℝ)]
    simp
  | succ n ih =>
    have mul (B C : E →L[ℝ] E) : (B*C).det = B.det*C.det :=
      LinearMap.det_comp B.toLinearMap C.toLinearMap
    rw [prefix_succ,Finset.sum_range_succ,mul,abs_mul,Real.log_mul
      (determinant_positive (prefix_injective inj s n)).ne'
      (determinant_positive (inj _)).ne',ih]
    rfl

variable {M A : Type} {B : M × A → E →L[ℝ] E}

def spectrum (B : M × A → E →L[ℝ] E) (d : ℕ) (n : ℕ) (y : Paths M A) :=
  logs d (prefixMap B (pack y) n)

theorem spectrum_determinant (rank : finrank ℝ E = d)
    (inj : ∀ i, Function.Injective (B i)) :
    Determinant (spectrum B d) (detAbs B) := by
  intro y n
  rw [spectrum,log_volume rank (prefix_injective inj (pack y) n) le_rfl,determinant_volume rank]
  exact log_det_prefix inj (pack y) n

theorem spectrum_operator (rank : finrank ℝ E = d)
    (inj : ∀ i, Function.Injective (B i)) (hk : k ≤ d) :
    sample (spectrum B d) k = operatorLog (exterior B k) := by
  funext w n
  rw [sample,spectrum,log_volume rank (prefix_injective inj _ n) hk]
  change _ = Real.log ‖prefixOp (exterior B k) (tailPath w) n‖
  rw [prefix_pull]
  rfl

theorem point_sign (B : M × A → E →L[ℝ] E) (n : ℕ) (y : Paths M A) (i : Fin d) :
    pointSides B n y i = -spectrum B d n y i := rfl

end Critical.Selected.Spectral
end
