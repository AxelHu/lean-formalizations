import Triangles.Recovery

/-! # Measurable projective flag coordinates and information on a graph -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Shorten
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Likelihood Fibres Mesh

section GraphLaw

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {v : Ω → Y} {F : Ω → Z}

lemma right_embed {e : Y → Z} (he : MeasurableEmbedding e)
    (ha : Measurable a) (hv : Measurable v) :
    Probe.info μ a (e ∘ v) = Probe.info μ a v := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (ha.prodMk hv).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) ha.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hv.aemeasurable
  have h := embed_kl ((MeasurableEmbedding.id (α := A)).prodMap he)
    (μ.map fun w ↦ (a w,v w)) ((μ.map a).prod (μ.map v))
  rw [Measure.map_map (measurable_id.prodMap he.measurable) (ha.prodMk hv),
    ← Measure.map_prod_map _ _ measurable_id he.measurable,Measure.map_id,
    Measure.map_map he.measurable hv] at h
  exact h

set_option synthInstance.maxHeartbeats 100000 in
theorem graph [StandardBorelSpace Y] [StandardBorelSpace Z]
    (ha : Measurable a) (hv : Measurable v) {g : Y → Z} (hg : Measurable g)
    (he : ∀ᵐ w ∂μ, F w = g (v w)) :
    Probe.info μ a (fun w ↦ (v w,F w)) = Probe.info μ a v := by
  let e : Y → Y × Z := fun y ↦ (y,g y)
  have hm : MeasurableEmbedding e := (measurable_id.prodMk hg).measurableEmbedding
    (fun _ _ h ↦ congrArg Prod.fst h)
  refine Eq.trans ?_ (right_embed (μ := μ) hm ha hv)
  unfold Probe.info
  have h₀ : (fun w ↦ (v w,F w)) =ᵐ[μ] e ∘ v :=
    he.mono fun _ h ↦ Prod.ext rfl h
  have h₁ : (fun w ↦ (a w,v w,F w)) =ᵐ[μ] fun w ↦ (a w,(e ∘ v) w) :=
    h₀.mono fun _ h ↦ Prod.ext rfl h
  rw [Measure.map_congr h₁, Measure.map_congr h₀]

end GraphLaw

section Flag

open Matrix
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {F : Ω → Frame d}

/-- Pairwise products of the normalized Plücker coordinates, one array per plane. -/
abbrev FlagSpace (d : ℕ) :=
  (i : Fin d) → Grade (Fin d) (level i) → Grade (Fin d) (level i) → ℝ

def flag (P : Frame d) : FlagSpace d := fun i j k ↦
  normal P (initial i) j * normal P (initial i) k

lemma left_frame (P : Frame d) (h : BorelFrame F) :
    BorelFrame fun x ↦ P * F x := by
  intro i j
  change Measurable fun x ↦ (P.val * (F x).val) i j
  simp only [mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ ↦ measurable_const.mul (h k j)

lemma plucker_meas (h : BorelFrame F) {n : ℕ} (s : Grade (Fin d) n) :
    Measurable fun x ↦ plucker (F x) s := by
  apply measurable_pi_iff.mpr
  intro i
  change Measurable fun x ↦ compound n (F x).val i s
  simp only [coefficient]
  apply measurable_det
  exact fun _ _ ↦ h _ _

lemma flag_meas (h : BorelFrame F) : Measurable (fun x ↦ flag (F x)) := by
  apply measurable_pi_iff.mpr
  intro i
  have hv := plucker_meas h (initial i)
  have hn : Measurable (fun x ↦ normal (F x) (initial i)) := hv.norm.inv.smul hv
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_pi_iff.mpr
  intro k
  exact ((measurable_pi_apply j).comp hn).mul ((measurable_pi_apply k).comp hn)

lemma flag_upper {P Q : Frame d} (h : Typical.Upper (Q⁻¹ * P : Frame d).val) :
    flag P = flag Q := by
  funext i j k
  have hl : Preserves (initial i) (Q⁻¹ * (1:Frame d) * P : Frame d).val := by
    rw [mul_one]
    exact h.preserve i
  obtain ⟨r,hr⟩ := normal_action hl
  rw [Units.val_one,compound_one,one_mulVec] at hr
  have ht := congrArg norm hr
  rw [norm_smul,normal_unit,normal_unit,mul_one,Real.norm_eq_abs] at ht
  have hc : r*r = 1 := by rw [← sq,← sq_abs,← ht,one_pow]
  rw [flag,flag,hr,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_mul_mul_comm,
    hc,one_mul]

end Flag

end Shorten
end
