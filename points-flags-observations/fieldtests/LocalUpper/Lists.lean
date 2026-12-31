import Shorten.Transfer

/-! # An exponential bound for samples with light reports -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalUpper
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past
open Likelihood Mesh

section Law

variable {Y : Type*} [MeasurableSpace Y] {P Q : Measure Y} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] {A : Set Y} {M : ℝ≥0∞}

lemma dominated_on (ha : P ≪ Q) (hm : MeasurableSet A)
    (h : ∀ y ∈ A, P.rnDeriv Q y ≤ M) : P A ≤ M * Q A := by
  rw [← Measure.setLIntegral_rnDeriv ha A]
  refine (setLIntegral_mono' (g := fun _ ↦ M) hm h).trans_eq ?_
  rw [setLIntegral_const]

variable {Ω B C W : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [StandardBorelSpace Ω] [Nonempty Ω]
    [StandardBorelSpace W] [Nonempty W] [MeasurableEq C]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {f : B → C}
    {w : Ω → W} {S : Set Ω} {l β K : ℝ≥0∞}

def price (μ : Measure Ω) (b : Ω → B) (w : Ω → W) (x : Ω) :=
  (μ.map (fun y ↦ (b y,w y))).rnDeriv ((μ.map b).prod (μ.map w)) (b x,w x)

theorem kept_small (hb : Measurable b) (hw : Measurable w) (hf : Measurable f)
    (ha : μ.map (fun y ↦ (b y,w y)) ≪ (μ.map b).prod (μ.map w))
    (K β M : ℝ≥0∞) :
    μ {x | price μ b w x ≤ M ∧ (f (b x),w x) ∈ wins μ (f ∘ b) w K β} ≤ M * (K * β) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hw.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hb.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (hb.prodMk hw).aemeasurable
  let L := μ.map (fun x ↦ (b x,w x))
  let R := (μ.map b).prod (μ.map w)
  let E := wins μ (f ∘ b) w K β
  have hE : MeasurableSet E := wins_m (hf.comp hb)
  have hu : Measurable (Prod.map f (id : W → W)) := hf.prodMap measurable_id
  let F := Prod.map f (id : W → W) ⁻¹' E
  let A := {z | L.rnDeriv R z ≤ M} ∩ F
  have hA : MeasurableSet A :=
    (measurableSet_le (Measure.measurable_rnDeriv _ _) measurable_const).inter (hu hE)
  have hl : R F ≤ K * β := by
    have h := independent_wins (μ := μ) (hf.comp hb) hw K β
    rw [← Measure.map_map hf hb,← Measure.map_id (μ := μ.map w),
      Measure.map_prod_map _ _ hf measurable_id,Measure.map_apply hu hE] at h
    exact h
  have he := dominated_on ha hA (fun z hz ↦ hz.1)
  rw [Measure.map_apply (hb.prodMk hw) hA] at he
  exact he.trans (mul_le_mul_right ((measure_mono inter_subset_right).trans hl) _)

end Law

section Split

variable {Ω B C W : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [StandardBorelSpace Ω] [Nonempty Ω]
    [StandardBorelSpace W] [Nonempty W] [MeasurableEq C]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {f : B → C}
    {w : Ω → W} {S : Set Ω} {l β K : ℝ≥0∞}

theorem list_bound (hb : Measurable b) (hw : Measurable w) (hf : Measurable f)
    (ha : μ.map (fun y ↦ (b y,w y)) ≪ (μ.map b).prod (μ.map w))
    (h : Cells μ (f ∘ b) w S l β) (K M : ℝ≥0∞) :
    μ {x | x ∈ S ∧ price μ b w x ≤ M} ≤ l * K⁻¹ + M * (K * β) := by
  have h₁ := FirstCut.discard (μ := μ) (v := K) hw (hf.comp hb) h.measurable h.list
  have h₂ := kept_small hb hw hf ha K β M
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h₁ h₂))
  rintro x ⟨hx,hx'⟩
  by_cases hk : x ∈ kept μ w (f ∘ b) K
  · exact Or.inr ⟨hx',h.light x hx,hk⟩
  exact Or.inl ⟨hx,hk⟩

lemma product (r t : ℝ) : mass r * mass t = mass (r+t) := by
  rw [mass,mass,mass,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

lemma inverse (r : ℝ) : (mass r)⁻¹ = mass (-r) := by
  rw [mass,mass,exp_neg,ENNReal.ofReal_inv_of_pos (exp_pos _)]

theorem rare {u b₀ η : ℝ} {n : ℕ}
    (hb : Measurable b) (hw : Measurable w) (hf : Measurable f)
    (ha : μ.map (fun y ↦ (b y,w y)) ≪ (μ.map b).prod (μ.map w))
    (h : Cells μ (f ∘ b) w S (mass ((b₀+η)*n)) (mass (-(u+b₀+4*η)*n))) :
    μ {x | x ∈ S ∧ price μ b w x ≤ mass ((u+η)*n)} ≤
      mass (-η*n) + mass (-η*n) := by
  apply (list_bound hb hw hf ha h (mass ((b₀+2*η)*n)) _).trans_eq
  rw [inverse,product,product,product]
  congr 2 <;> ring

end Split

end LocalUpper
end
