import SpectralModel

/-! A pathwise bound for every linear combination of the ordered
log singular values. It holds at all times, including zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [StandardBorelSpace A] [Countable A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {d : ℕ} {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {π : W → Paths M A} {shift : W ≃ᵐ W} {past : Past W}

variable {a : ℕ → Paths M A → Fin d → ℝ} {l : Fin d → ℝ}
    {D : M × A → ℝ} {h : ℝ}

theorem expansion (z : Fin d → ℝ) : (∑ i, z i • axis i) = z := by
  ext i
  simp [Finset.sum_apply,axis,Pi.single_apply]

omit [IsProbabilityMeasure ν] in
theorem linear_addUp (keep : MeasurePreserving shift ν ν)
    (L : (Fin d → ℝ) →ₗ[ℝ] Lp ℝ 2 ν) (z : Fin d → ℝ) :
    ∀ᵐ w ∂ν, ∀ n : ℕ, addUp shift (L z) w n =
      ∑ i, z i * addUp shift (L (axis i)) w n := by
  have e : ∀ᵐ w ∂ν, L z w = ∑ i, z i * L (axis i) w := by
    have m : ∀ᵐ w ∂ν, ∀ i, (z i • L (axis i)) w = z i * L (axis i) w :=
      ae_all_iff.mpr fun i => Lp.coeFn_smul (z i) (L (axis i))
    filter_upwards [m,lp_sum Finset.univ (fun i => z i • L (axis i))] with w sm s
    have a : L z = ∑ i, z i • L (axis i) := by
      simpa only [map_sum,map_smul] using congrArg L (expansion z).symm
    rw [a,s]
    exact Finset.sum_congr rfl fun i _ => sm i
  have t : ∀ᵐ w ∂ν, ∀ k : ℕ, L z (shift^[k] w) = ∑ i, z i * L (axis i) (shift^[k] w) :=
    ae_all_iff.mpr fun i => (keep.iterate i).quasiMeasurePreserving.ae e
  filter_upwards [t] with w hw
  intro n
  simp only [addUp,hw,Finset.mul_sum]
  exact Finset.sum_comm

omit [Countable A] [IsProbabilityMeasure ν] in
theorem Model.forms (Z : Model p a l D h ν π shift past) (z : Fin d → ℝ) :
    ∀ᵐ w ∂ν, ∃ C : ℝ, ∀ n : ℕ,
      |diagonalMean (a n (π w)) z - n * diagonalMean l z - addUp shift (Z.L z) w n| ≤ C := by
  filter_upwards [ae_all_iff.mpr Z.coordAll,linear_addUp Z.act.ergodic.toMeasurePreserving Z.L z]
    with w hw eq
  choose B b using hw
  refine ⟨∑ i, |z i| * B i,fun n => ?_⟩
  rw [eq n]
  simp only [diagonalMean,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show z i * a n (π w) i - n * (z i * l i) - z i * addUp shift (Z.L (axis i)) w n =
    z i * (a n (π w) i - n * l i - addUp shift (Z.L (axis i)) w n) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (b i n) (abs_nonneg _)

end Critical.Selected.Spectral
end
