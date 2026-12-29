import MeasurableAxes
import AffineLetters

/-! Obtain the whole chart and coding input from affine letters and
a negative almost-sure top exponent. -/
noncomputable section
open MeasureTheory Module Filter Topology
open FlagRecovery.Barrier FlagRecovery.Barrier.Passage
namespace Critical.Selected
variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A] [Nonempty A]
    [Countable A] [StandardBorelSpace A] {p : Measure (M × A)} [IsProbabilityMeasure p]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    (D : M × A → E →L[ℝ] E) (b : M × A → E)

def pointSides (n : ℕ) (y : Paths M A) : Fin d → ℝ :=
  affineSides (slopes D n (pastOf n pack y))

omit [Nonempty A] [Countable A] [StandardBorelSpace A] in
theorem affine_setup (i : M × A) (rank : finrank ℝ E = d) (pos : 0 < d)
    (inj : ∀ i, Function.Injective (D i))
    (mf : Measurable (fun y : (M × A) × E => D y.1 y.2 + b y.1))
    (int : Integrable (fun i => Real.log (1 + ‖b i‖)) p)
    {l : ℝ} (neg : l < 0)
    (rate : ∀ᵐ x ∂stream p, Tendsto
      (fun n : ℕ => Real.log ‖Passage.cylinder D (readWord x n)‖ / n) atTop (𝓝 l)) :
    ∃ X : (ℕ → M × A) → E, Measurable X ∧
      (∀ᵐ t ∂stream p, Tendsto (fun n => walkPoint D b n t) atTop (𝓝 (X t))) ∧
      Nonempty (Geometry p Unit (pointSides (d := d) D) (fun m a => X (pack (m,a)))) := by
  haveI : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (rank.symm ▸ pos)
  obtain ⟨ε,he,decay⟩ := negative_decay D inj neg rate
  obtain ⟨X,mx,lim,eq⟩ := measurable_address D b mf (affine_converges D b int he decay)
  refine ⟨X,mx,lim,⟨affineGeometry rank pos (slopes D) (slopes_inj D inj)
    (offsets D b i) X mx ?_⟩⟩
  filter_upwards [eq] with x hx
  intro n
  rw [offset_eq]
  exact hx n

omit [Nonempty A] [Countable A] [StandardBorelSpace A] [MeasurableSpace E] [BorelSpace E] in
theorem point_data [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    [MeasurableMul₂ (E →L[ℝ] E)] (rank : finrank ℝ E = d)
    (inj : ∀ i, Function.Injective (D i)) (md : Measurable D) (n : ℕ) :
    ∃ u : (Fin n → M × A) → Fin d → ℝ,
      Measurable u ∧ pointSides D n = u ∘ pastOf n pack :=
  ⟨_,measurable_axes (slopes_measurable D md n) (slopes_inj D inj n) rank,rfl⟩

end Critical.Selected
