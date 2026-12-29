import SpectralRigidity
import PointGauge
import BudgetRange

/-! Use of the entropy hypothesis for affine points. At full dimension
the only additional check is the exact one-letter determinant identity. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
open Critical.Returns
namespace Critical.Selected.Spectral
variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [StandardBorelSpace A] [Countable A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {d : ℕ} {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {π : W → Paths M A} {shift : W ≃ᵐ W} {past : Past W}
    {I G : Type} [Group G] {sgn : I → G} {g : M × A → I}
    [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
    {l : Fin d → ℝ} {absDet : M × A → ℝ} {h : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)] [MeasurableMul₂ (E →L[ℝ] E)]

def spectra (D : M × A → E →L[ℝ] E) (n : ℕ) (y : Paths M A) : Fin d → ℝ := -pointSides D n y

theorem point_carrier (D : M × A → E →L[ℝ] E) (b : M × A → E)
    (rank : Module.finrank ℝ E = d) (inj : ∀ i, Function.Injective (D i)) (md : Measurable D)
    (mf : Measurable (fun y : (M × A) × E => D y.1 y.2 + b y.1))
    (int : Integrable (fun i => Real.log (1 + ‖b i‖)) p)
    (Z : Model p (spectra D) l absDet h ν π shift past)
    (R : Walk (d := d) p (fun n x => spectra D n (unpack x)) g sgn)
    (clt : ReductiveInput d) (external : Principles ν)
    (sq : MemLp (surprise p) 2 p)
    (neg : ∀ i, l i < 0) (gap : ∃ i j, l i ≠ l j) (hp : 0 < h) (room : h ≤ -∑ i, l i)
    (imbalance : h = -∑ i, l i → ¬∀ᵐ t ∂p, mass p t = absDet t)
    (rate : ∀ i, ∀ᵐ y ∂marked p,
      Tendsto (fun n : ℕ => spectra D n y i / n) atTop (𝓝 (l i))) :
    ∃ X : (ℕ → M × A) → E, Measurable X ∧
      (∀ᵐ t ∂Critical.Selected.stream p, Tendsto (fun n => walkPoint D b n t) atTop (𝓝 (X t))) ∧
    ∃ (q : Fin d) (θ c : ℝ), θ ∈ Ioc (0:ℝ) 1 ∧ criticalPrice q θ (-l) = h ∧
      0 < c ∧ ∀ᵐ x ∂Critical.Selected.stream p.fst, ∃ Y : Set E, MeasurableSet Y ∧
        ((infinitePi (fun i => p.condKernel (x i))).map (fun a => X (pack (x,a)))) Yᶜ = 0 ∧
        Measure.mkMetric (binaryGauge (level q θ) c) Y = 0 := by
  have pos (i : Fin d) : 0 < (-l) i := neg_pos.mpr (neg i)
  obtain ⟨q,θ,ht,paid⟩ := budget_exists pos hp (by simpa using room)
  have ma (n : ℕ) : Measurable (spectra (d := d) D n) := by
    obtain ⟨f,mf,ef⟩ := point_data D rank inj md n
    have m : Measurable (pointSides (d := d) D n) := by
      rw [ef]
      exact mf.comp (measurable_pi_lambda _ fun i =>
        (measurable_pi_apply i.val).comp (packed p).measurable)
    exact m.neg
  have small : level q θ < d ∧ (∃ i j, (-l) i ≠ (-l) j) ∨
      level q θ = d ∧ (-Z.L) 1 ≠ Z.info := by
    rcases endpoint (q := q) ht (-l) with lt|⟨full,all⟩
    · exact .inl ⟨lt,by simpa using gap⟩
    · have eq : h = -∑ i, l i := by rw [← paid,all]; simp
      exact .inr ⟨full,fun imp => imbalance eq ((Z.balance_iff eq).mp imp)⟩
  have speed (i : Fin d) : ∀ᵐ y ∂marked p,
      Tendsto (fun n : ℕ => pointSides D n y i / n) atTop (𝓝 ((-l) i)) := by
    filter_upwards [rate i] with y ok
    simpa only [spectra,Pi.neg_apply,neg_div,neg_neg] using ok.neg
  have err (i : Fin d) : ∀ᵐ w ∂ν, ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |pointSides D n (π w) i - n * (-l) i - addUp shift ((-Z.L) (axis i)) w n| ≤ B := by
    simpa only [spectra,Pi.neg_apply,neg_neg] using Z.neg_coord i
  obtain ⟨i₀,_⟩ := (ae_of_all p (fun _ => trivial)).exists
  obtain ⟨X,mx,lim,z,_,nz,_,_,endgame⟩ :=
    point_gauge i₀ D b rank inj md mf int π Z.law pos ht paid speed
      (-Z.L) Z.info shift past Z.act Z.neg_diff Z.iy external (Z.negative_rigid R clt sq ma)
      small err Z.signal
  obtain ⟨c,hc,spare⟩ := positive_choice (pos (Tuple.sort (-l) q)) nz
  exact ⟨X,mx,lim,q,θ,c,ht,paid,hc,endgame c hc spare⟩

end Critical.Selected.Spectral
