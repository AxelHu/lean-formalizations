import Mesh.Boxes
import Likelihood.Column

/-! # Pointwise dimension and lists of actual grid reports -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Mesh
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut

section LocalPower

variable {Ω Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Y]
    {μ : Measure Ω} {b : Ω → Y} {x : Ω} {D η t : ℝ}

/-- Ball formulation of a lower bound for the lower local dimension.
It works at exceptional points off the support as well. -/
def Lower (μ : Measure Ω) (b : Ω → Y) (D : ℝ) (x : Ω) :=
  ∀ s : ℝ, s < D → ∀ᶠ r in 𝓝[>] (0:ℝ),
    μ {y | dist (b y) (b x) < r} ≤ ENNReal.ofReal (r ^ s)

theorem lower_scale (h : Lower μ b D x) (ht : 0 < t) (hη : 0 < η)
    {L : ℝ} (hL : 0 < L) :
    ∀ᶠ n in atTop, μ {y | dist (b y) (b x) < L * depth t n} ≤ mass ((η - D*t)*n) := by
  obtain ⟨s,hs,hD⟩ := exists_between (sub_lt_self D (div_pos hη ht))
  have hgap : 0 < η - (D-s)*t := by
    rw [sub_pos,← lt_div_iff₀ ht]
    linarith
  have hz : Tendsto (fun n : ℕ ↦ L * depth t n) atTop (𝓝[>] (0:ℝ)) := by
    have h₁ := tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (neg_neg_of_pos ht))
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall
      (fun n ↦ show 0 < L * depth t n from mul_pos hL (depth_pos _ _))⟩
    simpa only [mul_zero] using h₁.const_mul L
  have hd := tendsto_natCast_atTop_atTop.const_mul_atTop hgap
  filter_upwards [hz.eventually (h s hD),hd.eventually (eventually_ge_atTop (log L * s))]
    with n hn he
  apply hn.trans
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_def_of_pos (mul_pos hL (depth_pos t n)),exp_le_exp,
    log_mul hL.ne' (depth_pos t n).ne',depth,log_exp]
  linarith only [he]

end LocalPower

section RotatingGrid

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → Y} {f : Ξ × Y → Block d} {D a : ℝ}

def report (f : Ξ × Y → Block d) (t : ℝ) (n : ℕ) (z : Ξ × Y) : FirstCut.Address d :=
  index (depth t n) (f z)

lemma report_m (hf : Measurable f) (t : ℝ) (n : ℕ) : Measurable (report f t n) :=
  (index_m _).comp hf

def recorded (f : Ξ × Y → Block d) (b : Ω → Y) (t : ℝ) (n : ℕ) (z : Ξ) (x : Ω) :=
  report f t n (z,b x)

def light (μ : Measure Ω) (f : Ξ × Y → Block d) (b : Ω → Y)
    (t a η : ℝ) (n : ℕ) :=
  {x : Ξ × Ω | μ (cell (recorded f b t n x.1) (recorded f b t n x.1 x.2)) ≤ mass ((η-a)*n)}

lemma light_m (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hb : Measurable b) (t a η : ℝ) (n : ℕ) :
    MeasurableSet (light μ f b t a η n) := by
  let H := {x : (Ξ × Ω) × Ω | report f t n (x.1.1,b x.2) = report f t n (x.1.1,b x.1.2)}
  have hm : MeasurableSet H := measurableSet_eq_fun
    ((report_m hf _ _).comp ((measurable_fst.comp measurable_fst).prodMk (hb.comp measurable_snd)))
    ((report_m hf _ _).comp ((measurable_fst.comp measurable_fst).prodMk
      (hb.comp (measurable_snd.comp measurable_fst))))
  exact measurableSet_le (measurable_measure_prodMk_left (ν := μ) hm) measurable_const

end RotatingGrid

section Light

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → Y} {f : Ξ × Y → Block d} {D a : ℝ}

variable [PseudoMetricSpace Y]

/-- Each change of coordinates has its own distortion constant. -/
def ControlsDistance (f : Ξ × Y → Block d) (z : Ξ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ x y : Y, dist x y ≤ L * dist (f (z,x)) (f (z,y))

omit [IsProbabilityMeasure μ] [MeasurableSpace Ξ] [MeasurableSpace Y] in
theorem light_eventual {z : Ξ} {x : Ω} (hf : ControlsDistance f z) (hl : Lower μ b D x)
    (ht : 0 < t) (hη : 0 < η) (ha : a ≤ D*t) :
    ∀ᶠ n in atTop, (z,x) ∈ light μ f b t a η n := by
  obtain ⟨L,hL,h⟩ := hf
  filter_upwards [lower_scale hl ht hη hL] with n hn
  refine (measure_mono ?_).trans (hn.trans ?_)
  · intro y hy
    exact (h (b y) (b x)).trans_lt (mul_lt_mul_of_pos_left (same_address (depth_pos t n)
      (x := f (z,b y)) (y := f (z,b x)) hy) hL)
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (sub_le_sub_left ha _) (Nat.cast_nonneg _)))

theorem light_probability (hf : Measurable f) (hb : Measurable b)
    (hz : ∀ᵐ z ∂ν, ControlsDistance f z) (hl : ∀ᵐ x ∂μ, Lower μ b D x)
    (ht : 0 < t) (hη : 0 < η) (ha : a ≤ D*t) :
    Tendsto (fun n ↦ (ν.prod μ) (light μ f b t a η n)ᶜ) atTop (𝓝 0) := by
  apply Likelihood.discard (fun n ↦ light_m μ hf hb t a η n)
  have hf' : ∀ᵐ x ∂(ν.prod μ).map Prod.fst, ControlsDistance f x := by
    rwa [Measure.map_fst_prod,measure_univ,one_smul]
  have hl' : ∀ᵐ x ∂(ν.prod μ).map Prod.snd, Lower μ b D x := by
    rwa [Measure.map_snd_prod,measure_univ,one_smul]
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hf',
    ae_of_ae_map measurable_snd.aemeasurable hl'] with x hx hy
  exact light_eventual hx hy ht hη ha

end Light

section Enclosure

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → Y} {f : Ξ × Y → Block d} {D a : ℝ}

open Likelihood
variable {W : Type*} {w : Ω → W} {S : Set (Ξ × Ω)}

/-- A condition on the image of each word, before imposing a mass cutoff. -/
def Enclosed (c : Block m) (t δ : ℝ) (n : ℕ) (b : Ω → Y)
    (f : Ξ × Y → Block d) (w : Ω → W) (S : Set (Ξ × Ω)) (z : Ξ) :=
  ∀ a : W, Box c t δ n ((fun x ↦ f (z,b x)) '' {x | (z,x) ∈ S ∧ w x = a})

theorem enclosed_cells {E : ℕ → Type*} (c : Block m) (t a : ℝ) (hη : 0 < η) (hf : Measurable f)
    (hb : Measurable b) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ᶠ n in atTop, ∀ (w : Ω → E n) (S : Set (Ξ × Ω)), MeasurableSet S →
      ∀ z : Ξ, Enclosed c t (slackRate m η) n b f w S z →
        Cells μ (recorded f b t n z) w (Prod.mk z ⁻¹' (S ∩ light μ f b t a η n))
          (mass ((payment c t + η)*n)) (mass ((η-a)*n)) := by
  filter_upwards [boxes c t d hη] with n hn
  intro w S hS z hz
  refine ⟨(measurable_const.prodMk measurable_id) (hS.inter (light_m μ hf hb t a η n)),?_,
    fun _ hx ↦ hx.2⟩
  intro a'
  obtain ⟨R,hR,hw⟩ := hn _ (hz a')
  exact ⟨R,hR,fun x hx ha ↦ hw _ ⟨x,⟨hx.1,ha⟩,rfl⟩⟩

end Enclosure

section PatchProb

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → Y} {f : Ξ × Y → Block d} {D a : ℝ}

open Likelihood
variable {W : ℕ → Type*} {w : ∀ n, Ω → W n} [PseudoMetricSpace Y]

/-- A single reference is shared by the samples at a given length.
Exceptional sets can depend on the slack. -/
def Patches (ν : Measure Ξ) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b : Ω → Y) (f : Ξ × Y → Block d) (w : ∀ n, Ω → W n)
    (c : Block m) (t : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ S : ℕ → Set (Ξ × Ω),
    Tendsto (fun n ↦ (ν.prod μ) (S n)ᶜ) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, MeasurableSet (S n) ∧ ∀ᵐ z ∂ν,
      Enclosed c t δ n b f (w n) (S n) z

def available (D t : ℝ) (c : Block m) := D*t-payment c t

theorem Patches.probabilities (h : Patches ν μ b f w c t)
    (hf : Measurable f) (hb : Measurable b)
    (hz : ∀ᵐ z ∂ν, ControlsDistance f z) (hl : ∀ᵐ x ∂μ, Lower μ b D x)
    (ht : 0 < t) (hη : 0 < η) :
    ∃ S : ℕ → Set (Ξ × Ω), Tendsto (fun n ↦ (ν.prod μ).real (S n)ᶜ) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, MeasurableSet (S n) ∧ ∀ᵐ z ∂ν,
        Cells μ (fun x ↦ report f t n (z,b x)) (w n) (Prod.mk z ⁻¹' S n)
          (mass ((payment c t+η)*n)) (mass ((η-(available D t c+payment c t))*n)) := by
  obtain ⟨S,hs,he⟩ := h _ (room m hη).1
  have hx := light_probability hf hb hz hl ht hη le_rfl
  refine ⟨fun n ↦ S n ∩ light μ f b t (D*t) η n,?_,?_⟩
  · have hu := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (Likelihood.retain hs hx)
    simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_zero] using hu
  filter_upwards [he,enclosed_cells (E := W) c t (D*t) hη hf hb μ] with n hn hcell
  refine ⟨hn.1.inter (light_m μ hf hb _ _ _ _),?_⟩
  filter_upwards [hn.2] with z hz'
  rw [available,sub_add_cancel]
  exact hcell (w n) (S n) hn.1 z hz'

end PatchProb

end Mesh
end
