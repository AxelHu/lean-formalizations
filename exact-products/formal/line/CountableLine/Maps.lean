import CountableLine.Independent
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Report
variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : Law A} {S : Similarities A E}
variable [Countable A]

omit [Nonempty A] in
theorem IntegrableWords.line_hull (d : IntegrableWords p S)
    (dim : Module.finrank ℝ E = 1) (mov : ¬ ∃ z, ∀ i, S.f i z = z) :
    S.carrier p = ⊤ := by
  obtain ⟨x,hx⟩ := (IntegrableWords.carrier_ae p S).exists
  push Not at mov
  obtain ⟨i,hi⟩ := mov (S.Y x)
  have h : S.f i (S.Y x) ∈ S.carrier p := d.maps_carrier [i] hx
  apply top_unique
  intro y _
  obtain ⟨t,ht⟩ := exists_smul_eq_of_finrank_eq_one dim (sub_ne_zero.mpr hi) (y - S.Y x)
  have m : t • (S.f i (S.Y x) - S.Y x) + S.Y x ∈ S.carrier p :=
    (S.carrier p).smul_vsub_vadd_mem t h hx hx
  rwa [ht, sub_add_cancel] at m

omit [Nonempty A] in
theorem IntegrableWords.line_reader (d : IntegrableWords p S)
    (dim : Module.finrank ℝ E = 1) (mov : ¬ ∃ z, ∀ i, S.f i z = z)
    (n : ℕ) (x y : Path A) :
    S.observable p ⊥ n x = S.observable p ⊥ n y ↔
      points S.f (chunk n x) = points S.f (chunk n y) := by
  rw [S.observe_eq, d.line_hull dim mov]
  constructor
  · intro h
    ext z
    exact sub_eq_zero.mp (show _ - _ = (0:E) from h z (AffineSubspace.mem_top _ _ _))
  · intro h z _
    rw [h,sub_self]
    exact Submodule.zero_mem _

namespace UniformMaps

/-- Entropy of the actual maps, computed from their level masses.
There is no separation, freeness, chart or choice of representatives
in this definition. The unit is one nat. -/
def mapEntropy (p : Law A) (g : SimInput A E) (n : ℕ) : ℝ :=
  ∫ x, -Real.log (p.μ.real {y | points g.f (chunk n y) = points g.f (chunk n x)}) ∂p.μ

omit [Nonempty A] in
theorem map_entropy (p : Law A) (g : SimInput A E) (u : Uniform g)
    (d : IntegrableWords p (system u))
    (dim : Module.finrank ℝ E = 1) (mov : ¬ ∃ z, ∀ i, g.f i z = z) (n : ℕ) :
    mapEntropy p g n = (system u).entropy p ⊥ n := by
  rw [mapEntropy,Similarities.entropy,Report.H,←integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  have e : ((system u).observable p ⊥ n).fibre ((system u).observable p ⊥ n x) =
      {y | points g.f (chunk n y) = points g.f (chunk n x)} :=
    Set.ext fun y ↦ d.line_reader dim mov n y x
  change _ = Report.info p.μ ((system u).observable p ⊥ n) x * _
  rw [Report.info,bits, Report.mass, e, div_mul_cancel₀ _ log_two_pos.ne']

/-- Countable contractions on a real line, including reflections and
arbitrary exact overlaps, with a stationary one-state source. -/
theorem line (p : Law A) (g : SimInput A E) (u : Uniform g)
    (trivial : CommonStates.Readout.Trivial p.pair)
    (pos : ∀ i, p.μ {x | x 0 = i} ≠ 0) (ent : FiniteCost p.μ (letter A))
    (loss : HasFiniteIntegral (fun x ↦ -Real.log (g.r (x 0))) p.μ)
    (dim : Module.finrank ℝ E = 1) (mov : ¬ ∃ z, ∀ i, g.f i z = z) :
    ∃ h : ℝ, Tendsto (fun n : ℕ => mapEntropy p g n / n) atTop (𝓝 h) ∧
      Ball.Hausdorff (p.μ.map g.Y) (min 1 (h / Trip.chi p g.r)) := by
  have d := data u p trivial pos ent loss
  obtain ⟨a,b,_⟩ := dimension u p trivial pos ent loss dim
  refine ⟨_,a.congr' ?_,b⟩
  filter_upwards with n
  rw [map_entropy p g u d dim mov]

/-- Direct iid version. The maps, letter law and two moment assumptions
are the only input besides the dimension and nondegeneracy of the line. -/
theorem iid_line (ν : Measure A) [IsProbabilityMeasure ν]
    (g : SimInput A E) (u : Uniform g)
    (pos : ∀ i, ν {i} ≠ 0) (ent : Integrable (fun i ↦ bits (ν.real {i})) ν)
    (loss : Integrable (fun i ↦ -Real.log (g.r i)) ν)
    (dim : Module.finrank ℝ E = 1) (mov : ¬ ∃ z, ∀ i, g.f i z = z) :
    ∃ h : ℝ, Tendsto (fun n : ℕ => mapEntropy (productSource ν) g n / n) atTop (𝓝 h) ∧
      Ball.Hausdorff ((Line.independent ν).map g.Y)
        (min 1 (h / (∫ i, -Real.log (g.r i) ∂ν))) := by
  obtain ⟨a,b,_⟩ := iid_dimension ν g u pos ent loss dim
  have d := data u (productSource ν) (trivial_product ν)
    (fun i ↦ by rw [letter_mass]; exact pos i) (product_entropy ν ent)
    (((initial_letter ν).integrable_comp loss.1).mpr loss).2
  refine ⟨_, a.congr' ?_, b⟩
  filter_upwards with n
  rw [map_entropy _ g u d dim mov]

end UniformMaps
end CutOverlaps.History.Junction
end
