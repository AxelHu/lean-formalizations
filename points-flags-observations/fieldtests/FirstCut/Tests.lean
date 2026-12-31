import FirstCut.Rates
import FirstCut.Bound

/-! # One readable cut over an independent reference -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.FirstCut
open LocalTest.Masked.CutRecovery

section Resolving

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {k : ℕ} {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {j : Fin k} {d : Ω → ℝ}
    {W I : ℕ → Type*} [∀ n, MeasurableSpace (W n)] [∀ n, MeasurableSpace (I n)]
    [∀ n, StandardBorelSpace (W n)] [∀ n, MeasurableEq (I n)] {p : Rates k}

/-- Prefix and grid alphabets may vary with length. The approximating
graph entries are tested against d on a single large set per length. -/
def Tests (W I : ℕ → Type*) [∀ n, MeasurableSpace (W n)] [∀ n, MeasurableSpace (I n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Ω → B) (j : Fin k) (d : Ω → ℝ)
    (p : Rates k) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
    ∃ (N : ℕ → ℕ) (P : ∀ n, Survey k Ω B (W n) (I n)),
      Tendsto N atTop atTop ∧
      (∀ᶠ n in atTop, (P n).sizes = p.scales η (N n) ∧ (P n).Ready μ b j d δ) ∧
      Tendsto (fun n ↦ μ (P n).goodᶜ) atTop (𝓝 0)

theorem Tests.separation (H : Tests W I μ b j d p)
    (hb : Measurable b) (hp : 0 < p.margin) (δ : ℝ) (hδ : 0 < δ) : NoGap μ hb d δ := by
  obtain ⟨η,hη,hm⟩ := p.small_loss hp
  obtain ⟨N,P,hN,hn,hgood⟩ := H δ hδ η hη
  have hc := (mass_zero (neg_neg_of_pos hη)).comp hN
  have hb' := (p.vanishes hδ hm).comp hN
  have hz := (ENNReal.Tendsto.const_mul (hgood.add hc)
    (a := 2) (Or.inr (by norm_num))).add hb'
  rw [zero_add,mul_zero,zero_add] at hz
  have hzero : redraw μ hb id {z | 3 * δ ≤ |d z.1 - d z.2|} ≤ 0 := by
    apply ge_of_tendsto hz
    filter_upwards [hn] with n h
    have h' := (P n).first_bound hb hδ h.2
    rw [h.1,p.trimmed] at h'
    exact h'
  rw [NoGap,Measure.real,nonpos_iff_eq_zero.mp hzero,ENNReal.toReal_zero]

theorem Tests.read (H : Tests W I μ b j d p)
    (hb : Measurable b) (hd : Measurable d) (hp : 0 < p.margin) :
    Reads μ b d := read_slope hb hd (H.separation hb hp)

end Resolving

section Graph

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {k : ℕ} {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {j : Fin k} {d : Ω → ℝ}
    {W I : ℕ → Type*} [∀ n, MeasurableSpace (W n)] [∀ n, MeasurableSpace (I n)]
    [∀ n, StandardBorelSpace (W n)] [∀ n, MeasurableEq (I n)] {p : Rates k}

open LocalTest.Masked.Typical
variable {m : ℕ} {F : Ω → CutRecovery.Frame m}

/-- Test every entry of the graph at the selected cut. Its row can
be chosen in advance. The coefficients need only converge in probability. -/
def Across (W I : ℕ → Type*) [∀ n, MeasurableSpace (W n)] [∀ n, MeasurableSpace (I n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Ω → B)
    (F : Ω → CutRecovery.Frame m) (p : Rates k) : Prop :=
  ∀ i j : Fin m, k ≤ i.val → ∀ hj : j.val < k,
    Tests W I μ b ⟨j.val,hj⟩ (fun x ↦ proj (F x) k i j) p

theorem Across.visible (H : Across W I μ b F p) (hb : Measurable b)
    (hf : BorelFrame F) (hF : ∀ᵐ x ∂μ, Lower (F x)) (hp : 0 < p.margin) :
    Visible μ b F k := by
  apply visible_of_graph hF
  exact fun i j hi hj ↦ (H i j hi hj).read hb (proj_m hf _ _ _) hp

variable [Nonempty B] [∀ n, Nonempty (W n)] {C V : ℕ → Type*}
    [∀ n, MeasurableSpace (C n)] [∀ n, MeasurableSpace (V n)]
    [∀ n, StandardBorelSpace (C n)] [∀ n, StandardBorelSpace (V n)]

theorem Across.frame (H : Across W I μ b F p) (hb : Measurable b)
    (hf : BorelFrame F) (hF : ∀ᵐ x ∂μ, Lower (F x)) (hp : 0 < p.margin)
    (h0 : 0 < k) (hk : k < m) (A : Experiments C W V μ b F) :
    ∃ R : B → CutRecovery.Frame m, BorelFrame R ∧ ∀ᵐ x ∂μ, F x = R (b x) :=
  A.frame hb hf hF h0 hk (H.visible hb hf hF hp)

end Graph

section Together

open FlagRecovery.Decoder

variable {Ξ Ω B : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ}
    {b : Ω → B} {f : Ξ × Ω → ℝ}

theorem canonical (hb : Measurable b) {d : Ω → ℝ} (h : Reads μ b d) :
    ∀ᵐ x ∂μ, decode μ b d (b x) = d x := by
  obtain ⟨r,_,hr⟩ := h
  have h1 : ∀ᵐ x ∂(redraw μ hb id).map Prod.fst, r (b x) = d x := by
    rwa [(left_law (μ := μ) hb).map_eq]
  have h2 : ∀ᵐ x ∂(redraw μ hb id).map Prod.snd, r (b x) = d x := by
    rwa [(right_law (μ := μ) hb).map_eq]
  apply read_of_twins
  filter_upwards [shared hb,ae_of_ae_map measurable_fst.aemeasurable h1,
    ae_of_ae_map measurable_snd.aemeasurable h2] with p hp ha hc
  exact hc.symm.trans ((congrArg r hp).trans ha)

/-- The fibrewise hypotheses are plain existences. The decoder
uses a single kernel on the sample space, independent of the reference. -/
theorem joint_reader (hb : Measurable b) (hf : Measurable f)
    (h : ∀ᵐ z ∂ν, Reads μ b (fun x ↦ f (z,x))) :
    Reads (ν.prod μ) (observation b) f := by
  let F := fun y : Ξ × B ↦ decode μ b (fun x ↦ f (y.1,x)) y.2
  have hm : Measurable F := by
    let K : Kernel (Ξ × B) Ω := (posterior μ b id).comap Prod.snd measurable_snd
    have hv : Measurable fun p : (Ξ × B) × Ω ↦ f (p.1.1,p.2) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact (hv.exp.ennreal_ofReal.lintegral_kernel_prod_right' (κ := K)).ennreal_toReal.log
  refine ⟨F,hm,?_⟩
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hm.comp (CutRecovery.observed (Ξ := Ξ) hb)) hf)).mpr
  filter_upwards [h] with z hz
  exact canonical hb hz

end Together

section Visible

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {k : ℕ} {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {j : Fin k} {d : Ω → ℝ}
    {W I : ℕ → Type*} [∀ n, MeasurableSpace (W n)] [∀ n, MeasurableSpace (I n)]
    [∀ n, StandardBorelSpace (W n)] [∀ n, MeasurableEq (I n)] {p : Rates k}

open LocalTest.Masked.Typical
variable {m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {F : Ξ × Ω → CutRecovery.Frame m}

/-- First fix the reference. In this order the word remains absolutely
continuous with respect to an independent copy in the likelihood step.
Only after the transverse test do we combine the measurable readings. -/
theorem visible_cut (hb : Measurable b) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂ν.prod μ, Lower (F x)) (hp : 0 < p.margin)
    (H : ∀ᵐ z ∂ν, Across W I μ b (fun x ↦ F (z,x)) p) :
    Visible (ν.prod μ) (observation b) F k := by
  intro i j
  apply joint_reader hb (proj_m hF _ i j)
  filter_upwards [H,Measure.ae_ae_of_ae_prod h] with z hz h'
  have hc : BorelFrame fun x ↦ F (z,x) :=
    fun a c ↦ (hF a c).comp (measurable_const.prodMk measurable_id)
  exact hz.visible hb hc h' hp i j

end Visible

end LocalTest.Masked.FirstCut
end
