import Mesh.Singular
import Mesh.Residual

/-! # Axis bounds and stationary tails -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Mesh
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut

section LargeSets

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Z} [IsProbabilityMeasure ν]
    {D H : ℕ → Set Ω} {Q : ℕ → Ω → Prop}

structure Large (μ : Measure Ω) (D : ℕ → Set Ω) : Prop where
  measurable : ∀ n, MeasurableSet (D n)
  tendsto : Tendsto (fun n ↦ μ (D n)ᶜ) atTop (𝓝 0)

omit [IsProbabilityMeasure μ] in
theorem Large.inter (h : Large μ D) (h' : Large μ H) :
    Large μ (fun n ↦ D n ∩ H n) :=
  ⟨fun n ↦ (h.measurable n).inter (h'.measurable n),Likelihood.retain h.tendsto h'.tendsto⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Large.pull {T : ℕ → Z → Ω} (h : Large μ D) (ht : ∀ n, MeasurePreserving (T n) ν μ) :
    Large ν (fun n ↦ T n ⁻¹' D n) := by
  refine ⟨fun n ↦ (ht n).measurable (h.measurable n),h.tendsto.congr ?_⟩
  intro n
  exact ((ht n).measure_preimage (h.measurable n).compl.nullMeasurableSet).symm

omit [IsProbabilityMeasure μ] in
theorem conull (h : ∀ n, ∀ᵐ x ∂μ, Q n x) :
    ∃ D : ℕ → Set Ω, Large μ D ∧ ∀ n x, x ∈ D n → Q n x := by
  let S := fun n ↦ {x | ¬ Q n x}
  refine ⟨fun n ↦ (toMeasurable μ (S n))ᶜ,⟨fun n ↦ (measurableSet_toMeasurable _ _).compl,?_⟩,?_⟩
  · apply tendsto_const_nhds.congr
    intro n
    rw [compl_compl,measure_toMeasurable]
    exact (ae_iff.mp (h n)).symm
  intro n x hx
  exact of_not_not fun hn ↦ hx (subset_toMeasurable μ (S n) hn)

theorem cutoff {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    {f : Ω → V} (hf : Measurable f) {η : ℝ} (hη : 0 < η) :
    Large μ (fun n ↦ {x | ‖f x‖ ≤ exp (η*n)}) := by
  have hm (n : ℕ) : MeasurableSet {x | ‖f x‖ ≤ exp (η*n)} :=
    measurableSet_le hf.norm measurable_const
  refine ⟨hm,Likelihood.discard hm ?_⟩
  have h := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hη)
  exact ae_of_all _ fun x ↦ h.eventually (eventually_ge_atTop ‖f x‖)

end LargeSets

section Speeds

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → Y} {f : Ξ × Y → Block d} {D a : ℝ}

open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    [MeasurableSpace (E →L[ℝ] Block d)] [BorelSpace (E →L[ℝ] Block d)]
    {W : ℕ → Type*} {w : ∀ n, Ω → W n} {A : ∀ n, W n → E →L[ℝ] E}
    {J : Ξ → E →L[ℝ] Block d} {T : ℕ → Ω → Ω} {y : Ω → E}
    {c' : Block (finrank ℝ E)}

/-- Only upper singular growth is used, with no independence of the axes
from the past or distinctness of the exponents. -/
def Speeds (μ : Measure Ω) (w : ∀ n, Ω → W n)
    (A : ∀ n, W n → E →L[ℝ] E) (c : Block (finrank ℝ E)) :=
  ∀ δ : ℝ, 0 < δ → ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
    ∀ i, axisLength (A n (w n x)) i ≤ width c δ n i

omit [MeasurableSpace E] [BorelSpace E] in
theorem Speeds.admissible (h : Speeds μ w A c')
    (hA : ∀ n, Measurable (A n ∘ w n)) (t : ℝ) (hη : 0 < η) :
    Large μ (fun n ↦ {x | A n (w n x) ∈ permitted c' t η n}) := by
  have hm (n : ℕ) : MeasurableSet {x | A n (w n x) ∈ permitted c' t η n} :=
    hA n (permitted_open _ _ _ _).measurableSet
  refine ⟨hm,Likelihood.discard hm ?_⟩
  filter_upwards [h η hη] with x hx
  filter_upwards [hx] with n hn
  exact allowed hn t

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)] in
theorem speeds_of_logs (h : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n ↦
    log (axisLength (A n (w n x)) i) / n) atTop (𝓝 (-c' i))) :
    Speeds μ w A c' := by
  intro δ hδ
  filter_upwards [h] with x hx
  apply eventually_all.mpr
  intro i
  have hlt : -c' i < δ-c' i := by linarith
  filter_upwards [(hx i).eventually (gt_mem_nhds hlt),eventually_gt_atTop 0] with n hn hp
  rcases eq_or_lt_of_le (length_nn (A n (w n x)) i) with he|he
  · rw [← he]
    exact (exp_pos _).le
  apply (Real.log_le_iff_le_exp he).mp
  exact ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hn).le

end Speeds

section Operators

variable {d m : ℕ} {t η u v : ℝ} {n : ℕ} {c : Block m}

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → Y} {f : Ξ × Y → Block d} {D a : ℝ}

open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
    [MeasurableSpace (E →L[ℝ] Block d)] [BorelSpace (E →L[ℝ] Block d)]
    {W : ℕ → Type*} {w : ∀ n, Ω → W n} {A : ∀ n, W n → E →L[ℝ] E}
    {J : Ξ → E →L[ℝ] Block d} {T : ℕ → Ω → Ω} {y : Ω → E}
    {c' : Block (finrank ℝ E)}

omit [MeasurableSpace Y] in
/-- The translation can be arbitrary. Only the reference and the word
are fixed across a slice. -/
theorem word_patches (hA : ∀ n, Measurable (A n ∘ w n))
    (hJ : Measurable J) (hy : Measurable y)
    (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (h : Speeds μ w A c') (t : ℝ)
    {o : ∀ n, Ξ → W n → Block d}
    (he : ∀ n, ∀ᵐ x ∂ν.prod μ, f (x.1,b x.2) =
      o n x.1 (w n x.2) + J x.1 (A n (w n x.2) (y (T n x.2)))) :
    Patches ν μ b f w c' t := by
  intro δ hδ
  let ε := δ / 3
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ : MeasurePreserving (@Prod.fst Ξ Ω) (ν.prod μ) ν := by
    refine ⟨measurable_fst,?_⟩
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have h₂ : MeasurePreserving (@Prod.snd Ξ Ω) (ν.prod μ) μ := by
    refine ⟨measurable_snd,?_⟩
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  have hL := (cutoff (μ := ν) hJ hε).pull (fun _ ↦ h₁)
  have hu := (cutoff hy hε).pull (fun n ↦ (hT n).comp h₂)
  have ha := (h.admissible hA t hε).pull (fun _ ↦ h₂)
  obtain ⟨S,hS,hg⟩ := conull he
  let R := ((hS.inter hL).inter hu).inter ha
  refine ⟨_,R.tendsto,Eventually.of_forall fun n ↦ ⟨R.measurable n,ae_of_all _ fun z a ↦ ?_⟩⟩
  by_cases hex : ‖J z‖ ≤ allowance ε n ∧ A n a ∈ permitted c' t ε n
  · obtain ⟨hz,ha'⟩ := hex
    rw [show δ = 3*ε by unfold ε; ring]
    apply (enclosed (o n z a) hz ha').mono
    rintro _ ⟨x,⟨⟨⟨⟨hx,_⟩,hy'⟩,_⟩,hax⟩,rfl⟩
    refine ⟨y (T n x),hy',?_⟩
    have hr := hg n (z,x) hx
    simp only [hax] at hr
    exact hr.symm
  apply (empty_box c' t δ n d).mono
  rintro _ ⟨x,⟨⟨⟨⟨_,hz⟩,_⟩,ha'⟩,hax⟩,rfl⟩
  apply (hex ⟨hz,?_⟩).elim
  rw [← hax]
  exact ha'

end Operators

end Mesh
end
