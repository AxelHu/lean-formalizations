import Thickness.Transfer
import Thickness.Overlap

/-! # An information bound from simultaneous approximation -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Thickness

section Step

variable {A Y : Type*} [MeasurableSpace A] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    {p : Measure A} [IsProbabilityMeasure p] {μ : Measure Y} [IsProbabilityMeasure μ]
    {T : A × Y → Y} {C : A × Y → ℝ} {r : ℝ}

omit [IsProbabilityMeasure p] in
/-- The change of variables below is only at the level of masses.
The transformation itself may depend measurably on a general letter. -/
theorem compare_joint (hT : Measurable T) (hs : (p.prod μ).map T = μ)
    (hr : 0 < r) (hC : Integrable C (p.prod μ))
    (hw : ∀ᵐ a ∂p, Wide μ (fun x => T (a,x)) (fun x => C (a,x)) r)
    {f ℓ : A × Y → ℝ} (hf : Measurable f) (hl : Measurable ℓ)
    (h : ∀ a x y, dist y x < 4*r → ℓ (a,x) ≤ f (a,y)) :
    (∫⁻ z, ENNReal.ofReal (exp (ℓ (z.1,T z) - C z +
      (localCost μ r z.2 - localCost μ r (T z)))) ∂p.prod μ) ≤
      ∫⁻ z, ENNReal.ofReal (exp (f z)) ∂p.prod μ := by
  let g := fun z : A × Y => ENNReal.ofReal (exp (ℓ (z.1,T z))) *
    μ (ball (T z) (2*r)) * (μ (ball z.2 (2*r)))⁻¹ * ENNReal.ofReal (exp (-C z))
  have ha : ∀ᵐ z ∂p.prod μ, 0 < μ (ball (T z) (2*r)) := by
    apply ae_of_ae_map (p := fun y => 0 < μ (ball y (2*r))) hT.aemeasurable
    rw [hs]
    exact positive_ae _ (by positivity)
  have hm : AEMeasurable g (p.prod μ) :=
    (((hl.comp (measurable_fst.prodMk hT)).exp.ennreal_ofReal.mul
      ((mass_meas _).comp hT)).mul
        ((mass_meas _).comp measurable_snd).inv).aemeasurable.mul
          hC.aemeasurable.neg.exp.ennreal_ofReal
  apply le_trans _ (b := ∫⁻ z, g z ∂p.prod μ)
  · rw [lintegral_prod g hm,lintegral_prod _ hf.exp.ennreal_ofReal.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [hw] with a hwa
    exact hwa.compare (ℓ := fun y => ENNReal.ofReal (exp (ℓ (a,y))))
      ((hf.comp measurable_prodMk_left).exp.ennreal_ofReal)
      (fun x y hy => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (h a _ _ hy)))
  apply lintegral_mono_ae
  filter_upwards [ha,Measure.quasiMeasurePreserving_snd.ae
    (positive_ae μ (show 0 < 2*r by positivity))] with z hy hx
  exact (cost_identity hx hy _ _).le

theorem one_scale (hT : Measurable T) (hs : (p.prod μ).map T = μ)
    (hr : 0 < r) (hC : Integrable C (p.prod μ))
    (hw : ∀ᵐ a ∂p, Wide μ (fun x => T (a,x)) (fun x => C (a,x)) r)
    {f ℓ : A × Y → ℝ} (hf : Measurable f) (hl : Measurable ℓ)
    {K : ℝ} (hfk : ∀ z, |f z| ≤ K) (hlk : ∀ z, |ℓ z| ≤ K)
    (h : ∀ a x y, dist y x < 4*r → ℓ (a,x) ≤ f (a,y)) :
    (∫ z, ℓ (z.1,T z) ∂p.prod μ) + 1 ≤ (∫ z, C z ∂p.prod μ) +
      ∫ z, exp (f z) ∂p.prod μ := by
  have hi : Integrable (fun z => ℓ (z.1,T z)) (p.prod μ) :=
    Probe.bounded _ (hl.comp (measurable_fst.prodMk hT)) (fun _ => hlk _)
  have he := stationary_exp measurable_snd hT
    (by rw [hs,Measure.map_snd_prod,measure_univ,one_smul]) (cost_meas μ r) (cost_nn μ r)
    (hi.sub hC) (Probe.bounded_exp _ hf hfk) (fun _ => (exp_pos _).le)
    (compare_joint hT hs hr hC hw hf hl h)
  simp only [Pi.sub_apply] at he
  rw [integral_sub hi hC] at he
  linarith

end Step

section Capacity

variable {A Y : Type*} [MeasurableSpace A] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    {p : Measure A} [IsProbabilityMeasure p] {μ : Measure Y} [IsProbabilityMeasure μ]
    {T : A × Y → Y} {C : A × Y → ℝ} {r : ℝ}

/-- Arbitrarily fine radii suffice. The integrable charge at a radius
can depend on the input point as well as the letter. -/
def Budget (p : Measure A) (μ : Measure Y) (T : A × Y → Y) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (r : ℝ) (C : A × Y → ℝ),
    0 < r ∧ 4*r ≤ ε ∧ Integrable C (p.prod μ) ∧
    (∀ᵐ a ∂p, Wide μ (fun x => T (a,x)) (fun x => C (a,x)) r) ∧
    (∫ z, C z ∂p.prod μ) ≤ b + ε

variable {b : ℝ}

omit [BorelSpace Y] [SecondCountableTopology Y] [IsProbabilityMeasure p] [IsProbabilityMeasure μ] in
theorem budget_of_uniform (hC : Integrable C (p.prod μ))
    (hw : ∀ r : ℝ, 0 < r → ∀ᵐ a ∂p, Wide μ (fun x => T (a,x)) (fun x => C (a,x)) r)
    (hb : (∫ z, C z ∂p.prod μ) ≤ b) : Budget p μ T b := by
  intro ε hε
  exact ⟨ε/4,C,by positivity,by linarith,hC,hw _ (by positivity),by linarith⟩

theorem Budget.test (hv : Budget p μ T b) (hT : Measurable T) (hs : (p.prod μ).map T = μ)
    {e : A → ℝ} (he : Measurable e) {f : ℝ × Y → ℝ} (hf : Continuous f)
    {K : ℝ} (hk : ∀ z, |f z| ≤ K) :
    (∫ z, f (e z.1,T z) ∂p.prod μ) + 1 ≤ b + ∫ z, exp (f (e z.1,z.2)) ∂p.prod μ := by
  let δ (n : ℕ) := 1 / ((n:ℝ)+1)
  have hd (n) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F := fun z : A × Y => (e z.1,T z)
  let g := fun z : A × Y => (e z.1,z.2)
  have hF : Measurable F := (he.comp measurable_fst).prodMk hT
  have hg : Measurable g := (he.comp measurable_fst).prodMk measurable_snd
  have hx : Tendsto (fun n => ∫ z, lower f (δ n) (F z) ∂p.prod μ)
      atTop (𝓝 (∫ z, f (F z) ∂p.prod μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun n => ((lower_measurable hk (hd n)).comp hF).aestronglyMeasurable) (integrable_const _)
    · exact fun n => ae_of_all _ fun z => by simpa using lower_bounded hk (hd n) (F z)
    exact ae_of_all _ fun z => lower_tendsto hf hk (F z) hd ht
  have hy := (ht.const_add b).add_const (∫ z, exp (f (g z)) ∂p.prod μ)
  rw [add_zero] at hy
  apply le_of_tendsto_of_tendsto (hx.add_const 1) hy
  refine Eventually.of_forall fun n => ?_
  obtain ⟨r,C,hr,hr',hi,hw,hb⟩ := hv _ (hd n)
  apply le_trans _ (add_le_add_left hb _)
  apply one_scale hT hs hr hi hw (hf.measurable.comp hg)
    ((lower_measurable hk (hd n)).comp hg) (fun _ => hk _)
    (fun _ => lower_bounded hk (hd n) _)
  intro a x y h
  apply lower_le hk
  change dist (e a,y) (e a,x) < δ n
  rw [dist_prod_same_left]
  exact h.trans_le hr'

/-- A metric entropy bound for arbitrary Borel alphabets. The only
stationarity used is equality of the two marginal point laws. -/
theorem Budget.information [StandardBorelSpace A] (hv : Budget p μ T b)
    (hT : Measurable T) (hs : (p.prod μ).map T = μ) :
    Probe.info (p.prod μ) Prod.fst T ≤ ENNReal.ofReal b := by
  let e := embeddingReal A
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal A
  let F := fun z : A × Y => (e z.1,T z)
  let g := fun z : A × Y => (e z.1,z.2)
  have hF : Measurable F := (he.measurable.comp measurable_fst).prodMk hT
  have hg : Measurable g := (he.measurable.comp measurable_fst).prodMk measurable_snd
  rw [← Probe.info_embed he measurable_fst hT,Probe.info,
    ← Measure.map_map he.measurable measurable_fst,Measure.map_fst_prod,measure_univ,
    one_smul,hs,← Measure.map_id (μ := μ)]
  rw [Measure.map_prod_map _ _ he.measurable measurable_id,Measure.map_id]
  change klDiv ((p.prod μ).map F) ((p.prod μ).map g) ≤ _
  haveI := Measure.isProbabilityMeasure_map (μ := p.prod μ) hF.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := p.prod μ) hg.aemeasurable
  apply Probe.Upper.div_le
  intro f hf K hk
  rw [integral_map hF.aemeasurable hf.aestronglyMeasurable,
    integral_map hg.aemeasurable hf.rexp.aestronglyMeasurable]
  exact hv.test hT hs he.measurable hf hk

end Capacity

end LocalTest.Masked.Thickness
end
