import SpectralTape

/-! The signs in this model are those of log singular values.
The point costs use minus this model. The trace is an exact
one-step identity, including cases of degenerate covariance. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [StandardBorelSpace A] [Countable A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {d : ℕ} {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {π : W → Paths M A} {shift : W ≃ᵐ W} {past : Past W}

structure Model (p : Measure (M × A)) [IsProbabilityMeasure p]
    (a : ℕ → Paths M A → Fin d → ℝ) (l : Fin d → ℝ) (D : M × A → ℝ)
    (h : ℝ) (ν : Measure W) (π : W → Paths M A) (shift : W ≃ᵐ W) (past : Past W) where
  law : MeasurePreserving π ν (marked p)
  act : PastAction ν shift past
  L : (Fin d → ℝ) →ₗ[ℝ] Lp ℝ 2 ν
  info : Lp ℝ 2 ν
  diff : ∀ z, Tick past shift (L z)
  iy : Tick past shift info
  coordAll : ∀ i, ∀ᵐ w ∂ν, ∃ B : ℝ, ∀ n : ℕ,
    |a n (π w) i - n * l i - addUp shift (L (axis i)) w n| ≤ B
  signal : ∀ᵐ w ∂ν, ∀ n : ℕ,
    -Real.log ((p.condKernel ((π w).1 n)).real {(π w).2 n}) - h = info (shift^[n] w)
  trace : ∀ᵐ w ∂ν, L 1 w = Real.log (D (pack (π w) 0)) - ∑ i, l i
  positive : ∀ᵐ t ∂p, 0 < D t
  measurable : Measurable D

variable {a : ℕ → Paths M A → Fin d → ℝ} {l : Fin d → ℝ}
    {D : M × A → ℝ} {h : ℝ}

omit [IsProbabilityMeasure ν] in
theorem negative_addUp (keep : MeasurePreserving shift ν ν) (z : Lp ℝ 2 ν) :
    ∀ᵐ w ∂ν, ∀ n : ℕ, addUp shift (-z) w n = -addUp shift z w n := by
  have e : ∀ᵐ w ∂ν, ∀ i : ℕ, (-z : Lp ℝ 2 ν) (shift^[i] w) = -z (shift^[i] w) :=
    ae_all_iff.mpr fun i => (keep.iterate i).quasiMeasurePreserving.ae (Lp.coeFn_neg z)
  filter_upwards [e] with w hw
  intro n
  simp only [addUp, hw,Finset.sum_neg_distrib]

namespace Model

variable (Z : Model p a l D h ν π shift past)

omit [Countable A] [IsProbabilityMeasure ν] in
theorem coord (i : Fin d) :
    ∀ᵐ w ∂ν, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |a n (π w) i - n * l i - addUp shift (Z.L (axis i)) w n| ≤ B :=
  (Z.coordAll i).mono fun _ h => h.imp fun _ s => Eventually.of_forall s

omit [Countable A] [IsProbabilityMeasure ν] in
theorem neg_diff (z : Fin d → ℝ) : Tick past shift ((-Z.L) z) := by
  simpa using (Z.diff z).smul (-1)

omit [Countable A] [IsProbabilityMeasure ν] in
theorem neg_coord (i : Fin d) :
    ∀ᵐ w ∂ν, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |-a n (π w) i - n * (-l i) - addUp shift ((-Z.L) (axis i)) w n| ≤ B := by
  filter_upwards [Z.coord i,negative_addUp Z.act.ergodic.toMeasurePreserving
    (Z.L (axis i))] with w hw eq
  obtain ⟨B,b⟩ := hw
  refine ⟨B,?_⟩
  filter_upwards [b] with n hn
  rw [LinearMap.neg_apply,eq n,mul_neg,neg_sub_neg,sub_neg_eq_add]
  rw [← abs_neg]
  convert hn using 2
  ring

omit [IsProbabilityMeasure ν] in
theorem balance_iff (paid : h = -∑ i, l i) :
    (-Z.L) 1 = Z.info ↔ ∀ᵐ t ∂p, mass p t = D t := by
  have one := first_law Z.law
  have eq : (∀ᵐ w ∂ν, mass p (pack (π w) 0) = D (pack (π w) 0)) ↔
      ∀ᵐ t ∂p, mass p t = D t := by
    have a := ae_map_iff (μ := ν) one.measurable.aemeasurable
      (p := fun t => mass p t = D t) (measurableSet_eq_fun mass_measurable Z.measurable)
    rw [one.map_eq] at a
    exact a.symm
  rw [← eq,LinearMap.neg_apply]
  have s : ∀ᵐ w ∂ν, Z.info w = -Real.log (mass p (pack (π w) 0)) - h :=
    Z.signal.mono fun _ t => (t 0).symm
  constructor
  · intro z
    filter_upwards [Z.trace,s,one.quasiMeasurePreserving.ae (mass_pos p),
      one.quasiMeasurePreserving.ae Z.positive,Lp.coeFn_neg (Z.L 1)] with w tr b m u neg
    rw [z,b] at neg
    change _ = -(Z.L 1 w) at neg
    rw [tr,paid] at neg
    exact Real.log_injOn_pos m u (by linarith only [neg])
  intro a
  apply Lp.ext
  filter_upwards [Z.trace,s,a,Lp.coeFn_neg (Z.L 1)] with w tr b e neg
  change _ = -(Z.L 1 w) at neg
  rw [neg,tr,b,e,paid]
  ring

end Model

end Critical.Selected.Spectral
end
