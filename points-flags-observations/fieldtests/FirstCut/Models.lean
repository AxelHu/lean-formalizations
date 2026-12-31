import FirstCut.Geometry
import FirstCut.Sampling

/-! # Geometry of the graph survey -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.FirstCut
open LocalTest.Masked.CutRecovery

section Scale

open Module Matrix
variable {k : ℕ}

abbrev Block (k : ℕ) := Fin k → ℝ
abbrev Square (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

/-- Spatial scales, determinant and probability bounds at a single length.
The quantity heavy is the reciprocal floor for first-word cell mass. -/
structure Scale where
  radius : ℝ
  diameter : ℝ
  gain : ℝ
  width : ℝ
  det : ℝ
  small : ℝ≥0∞
  count : ℝ≥0∞
  heavy : ℝ≥0∞
  light : ℝ≥0∞
  density : ℝ≥0∞
  input : 0 < radius
  output : 0 < diameter
  stretch : 0 < gain
  nondegenerate : 0 < det
  thin : gain * (4 * width) ≤ diameter

namespace Scale
variable (p : Scale)

/-- The price of one thin slice, before paying for either list or density. -/
def fee (k : ℕ) (δ : ℝ) := p.small * ENNReal.ofReal
  ((p.gain * δ * p.det)⁻¹ * (2 * p.diameter / p.radius)^k)

def bill (k : ℕ) (δ : ℝ) :=
  p.density * (p.count * (p.fee k δ * p.heavy * p.light))

lemma enough {δ a b : ℝ} (hδ : 0 < δ) (ha : δ ≤ |a|) (hb : p.det ≤ |b|) (k : ℕ) :
    p.small * ENNReal.ofReal (|(p.gain * a * b)⁻¹| *
      (2 * p.diameter / p.radius)^k) ≤ p.fee k δ := by
  have h := p.stretch
  have hd := p.nondegenerate
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg
    (div_nonneg (mul_nonneg (by norm_num) p.output.le) p.input.le) _)
  rw [abs_inv,abs_mul,abs_mul,abs_of_pos h]
  rw [← one_div,← one_div (p.gain * δ * p.det)]
  apply one_div_le_one_div_of_le (by positivity : 0 < p.gain * δ * p.det)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha h.le) hb hd.le (by positivity)
end Scale

end Scale

section Survey

open Module Matrix
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {k : ℕ} {Ω B W I : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W] [MeasurableSpace I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {j : Fin k}
    {d : Ω → ℝ} {δ : ℝ}

/-- Data for a single transverse row. The compatibility relation may
enforce the entire output box, although only one row is tested. -/
structure Survey (k : ℕ) (Ω B W I : Type*) [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W] [MeasurableSpace I] where
  sizes : Scale
  good : Set Ω
  word : Ω → W
  label : B → I
  compatible : Set (B × W)
  head : B → Block k
  target : B → ℝ
  input : Ω → Block k
  linear : W → Square k
  slope : W → Block k
  intercept : W → ℝ
  good_m : MeasurableSet good
  word_m : Measurable word
  label_m : Measurable label
  pass_m : MeasurableSet compatible
  input_m : Measurable input
  slope_m : ∀ i, Measurable fun w ↦ slope w i

namespace Survey
variable (P : Survey k Ω B W I)

def test (b : Ω → B) (j : Fin k) (δ : ℝ) :=
  {p : Ω × W | p.1 ∈ P.good ∧ (b p.1,p.2) ∈ P.compatible ∧
    δ ≤ |P.slope (P.word p.1) j - P.slope p.2 j|}

theorem test_m (hb : Measurable b) (j : Fin k) (δ : ℝ) :
    MeasurableSet (P.test b j δ) := by
  have h : Measurable (fun r : ℝ ↦ |r|) := continuous_abs.measurable
  exact (measurable_fst P.good_m).inter
    (((hb.comp measurable_fst).prodMk measurable_snd P.pass_m).inter
      (measurableSet_le measurable_const (h.comp
        ((((P.slope_m j).comp P.word_m).comp measurable_fst).sub
          ((P.slope_m j).comp measurable_snd)))))

def Accurate (b : Ω → B) (j : Fin k) (d : Ω → ℝ) (δ : ℝ) : Prop :=
  ∀ x ∈ P.good, (b x,P.word x) ∈ P.compatible ∧ |d x - P.slope (P.word x) j| ≤ δ

lemma detect (h : P.Accurate b j d δ) {x y : Ω} (hx : x ∈ P.good)
    (hy : y ∈ P.good) (he : b x = b y) (hh : 3 * δ ≤ |d y - d x|) :
    (x,P.word y) ∈ P.test b j δ := by
  have h1 := (h x hx).2
  obtain ⟨ht,h2⟩ := h y hy
  refine ⟨hx,show (b x,P.word y) ∈ P.compatible from he.symm ▸ ht,?_⟩
  change δ ≤ |P.slope (P.word x) j - P.slope (P.word y) j|
  have a := abs_sub_le (d x) (P.slope (P.word x) j) (d y)
  have b := abs_sub_le (P.slope (P.word x) j) (P.slope (P.word y) j) (d y)
  rw [abs_sub_comm (P.slope (P.word y) j)] at b
  rw [abs_sub_comm] at hh
  linarith only [a,b,hh,h1,h2]

end Survey

end Survey

section Shapes

open Module Matrix
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {k : ℕ} {Ω B W I : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W] [MeasurableSpace I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {j : Fin k}
    {d : Ω → ℝ} {δ : ℝ}

namespace Survey
variable (P : Survey k Ω B W I)

/-- Single-word geometry. The perturbation estimate can be checked
using an upper norm bound for the word and for each slope separately. -/
structure Geometry (b : Ω → B) : Prop where
  diameter : ∀ z t, P.label z = P.label t →
    ‖P.head z - P.head t‖ ≤ P.sizes.diameter
  model : ∀ x ∈ P.good, ∀ y ∈ P.good, P.word x = P.word y →
    P.head (b x) - P.head (b y) = P.linear (P.word x) *ᵥ (P.input x - P.input y)
  strip : ∀ z a, (z,a) ∈ P.compatible →
    near P.sizes.width (P.slope a) (P.intercept a) (P.head z) (P.target z)
  volume : ∀ z a, (z,a) ∈ P.compatible → P.sizes.det ≤ |(P.linear a).det|
  perturb : ∀ z a w, (z,a) ∈ P.compatible → (z,w) ∈ P.compatible →
    ∀ x, ‖x‖ < P.sizes.radius →
      ‖P.linear a *ᵥ x‖ < P.sizes.diameter ∧
      |P.sizes.gain * ((P.slope a - P.slope w) ⬝ᵥ (P.linear a *ᵥ x))| < P.sizes.diameter

/-- Work inside the fibre of the first word. No further conditioning
on the coarse cell or on the second word is imposed. -/
lemma section_cost [MeasurableSingletonClass W] [MeasurableSingletonClass I]
    (hb : Measurable b) (hδ : 0 < δ) (ha : P.Accurate b j d δ)
    (hg : P.Geometry b) {ξ : Measure Ω} [IsProbabilityMeasure ξ]
    {a : W} (hw : ∀ᵐ x ∂ξ, P.word x = a)
    (hm : ∀ y, ξ {x ∈ P.good | P.input x ∈ ball y P.sizes.radius} ≤ P.sizes.small)
    (z : W) (i : I) :
    ξ (slice (P.test b j δ) (P.label ∘ b) z i) ≤ P.sizes.fee k δ := by
  let E := slice (P.test b j δ) (P.label ∘ b) z i
  let S := E ∩ {x | P.word x = a}
  have hs : MeasurableSet S := (slice_m (P.test_m hb _ _) (P.label_m.comp hb) _ _).inter
    (P.word_m (measurableSet_singleton a))
  have hl : ξ E ≤ ξ S := by
    apply measure_mono_ae
    filter_upwards [hw] with x hx
    exact fun he ↦ ⟨he,hx⟩
  refine hl.trans ?_
  rcases S.eq_empty_or_nonempty with h0|⟨x0,h0⟩
  · rw [h0,measure_empty]
    exact zero_le _
  have first (x) (hx : x ∈ S) : (b x,a) ∈ P.compatible := by
    rw [← hx.2]
    exact (ha x hx.1.1.1).1
  have hslope : δ ≤ |P.slope a j - P.slope z j| := by
    rw [← h0.2]
    exact h0.1.1.2.2
  have hv := hg.volume _ _ (first x0 h0)
  have hj := sub_ne_zero.mp (abs_pos.mp (hδ.trans_le hslope))
  have hd := abs_pos.mp (P.sizes.nondegenerate.trans_le hv)
  apply le_trans _ (P.sizes.enough hδ hslope hv k)
  refine le_trans (band (μ := ξ) (α := P.sizes.small) (S := S) (Y := P.input) (X := P.head ∘ b) (Z := P.target ∘ b)
    (A := P.linear a) (d := P.slope a) (f := P.slope z)
    (b := P.intercept a) (c := P.intercept z) P.input_m hs hd
    P.sizes.stretch P.sizes.output P.sizes.input P.sizes.thin hj
    (hg.perturb _ _ _ (first x0 h0) h0.1.1.2.1) ?_ ?_ ?_ ?_) ?_
  · intro y
    apply le_trans _ (hm y)
    exact measure_mono fun _ hx ↦ ⟨hx.1.1.1.1,hx.2⟩
  · exact fun x hx ↦ hg.strip _ _ (first x hx)
  · exact fun x hx ↦ hg.strip _ _ hx.1.1.2.1
  · intro x hx y hy
    have hc : P.word x = P.word y := hx.2.trans hy.2.symm
    have he := hg.model x hx.1.1.1 y hy.1.1.1 hc
    rw [hx.2] at he
    exact ⟨he,hg.diameter _ _ (hx.1.2.trans hy.1.2.symm)⟩
  rw [Fintype.card_fin]
end Survey

end Shapes

end LocalTest.Masked.FirstCut
end
