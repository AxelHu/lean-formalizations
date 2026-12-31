import Fibres.KernelLaw

/-! # Uniform ball bounds with no subsequent normalization -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Fibres
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.CutRecovery

section CapEvent

variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ξ × Ω → Y}
variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {T : Ξ × Ω → Z} {r t D η : ℝ} {M : ℝ≥0∞}

/-- Evaluate in the original conditional law. No restriction or normalization
has been performed on that law when choosing the centres. -/
def safe (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ξ × Ω → Y)
    (T : Ξ × Ω → Z) (r : ℝ) (M : ℝ≥0∞) : Set (Ξ × Ω) :=
  {p | given μ f (p.1,f p) {y | dist (T (p.1,y)) (T p) < 3*r} ≤ M}

theorem safe_m (hf : Measurable f) (hT : Measurable T) (r : ℝ) (M : ℝ≥0∞) :
    MeasurableSet (safe μ f T r M) := by
  have h₁ : MeasurableSet {a : (Ξ × Ω) × Ω | dist (T (a.1.1,a.2)) (T a.1) < 3*r} :=
    measurableSet_lt ((hT.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).dist
      (hT.comp measurable_fst)) measurable_const
  have h₂ := Kernel.measurable_kernel_prodMk_left
    (κ := (given μ f).comap (fun p ↦ (p.1,f p)) (measurable_fst.prodMk hf)) h₁
  exact measurableSet_le h₂ measurable_const

def Local (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ξ × Ω → Y)
    (T : Ξ × Ω → Z) (D : ℝ) (p : Ξ × Ω) :=
  Mesh.Lower (given μ f (p.1,f p)) (fun y ↦ T (p.1,y)) D p.2

variable {ν : Measure Ξ} [IsProbabilityMeasure ν]

theorem safe_large (hf : Measurable f) (hT : Measurable T)
    (hl : ∀ᵐ x ∂ν.prod μ, Local μ f T D x) (ht : 0 < t) (he : 0 < η) :
    Mesh.Large (ν.prod μ) (fun n ↦ safe μ f T (Mesh.depth t n) (mass ((η-D*t)*n))) := by
  have hm (n : ℕ) := safe_m (μ := μ) hf hT (Mesh.depth t n) (mass ((η-D*t)*n))
  refine ⟨hm,Likelihood.discard hm ?_⟩
  filter_upwards [hl] with x hx
  exact Mesh.lower_scale hx ht he (by norm_num : (0:ℝ) < 3)

end CapEvent

section CapTransfer

variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ξ × Ω → Y}

variable {W Λ : Type*} [MeasurableSpace W] [MeasurableSpace Λ] {ν : Measure W}
    [IsProbabilityMeasure ν] {P : Measure Λ} [IsProbabilityMeasure P] {R : W → Ξ}
    {g : Λ → W × Ω} {b : Λ → W × Y}
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
variable [StandardBorelSpace Λ] [Nonempty Λ] [StandardBorelSpace W]
variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {T : Ξ × Ω → Z} {r t D η : ℝ} {M : ℝ≥0∞}

/-- Centres may be selected after fixing the past and the tail reading.
Only points in S are counted. No factor involving the conditional
probability of retention occurs. -/
theorem small_fibres (hR : Measurable R) (hf : Measurable f) (hT : Measurable T)
    (hg : MeasurePreserving g P (ν.prod μ)) (hb : b = inquire R f ∘ g)
    {S : Set Λ} {d : Λ → Z} (hr : 0 < r)
    (hs : ∀ x ∈ S, (R (g x).1,(g x).2) ∈ safe μ f T r M)
    (hd : ∀ x ∈ S, d x = T (R (g x).1,(g x).2)) :
    ∀ᵐ a ∂P.map b, ∀ y : Z,
      posterior P b id a {x ∈ S | dist (d x) y ≤ r} ≤ M := by
  filter_upwards [transported hR hf hg hb] with a ha
  have co (x : Λ) (hx : b x = a) :
      (g x).1 = a.1 ∧ f (R (g x).1,(g x).2) = a.2 := by
    rw [hb] at hx
    exact ⟨congrArg Prod.fst hx,congrArg Prod.snd hx⟩
  intro y
  by_cases h : ∃ x ∈ S, b x = a ∧ dist (d x) y ≤ r
  · obtain ⟨x,hx,he,hy⟩ := h
    have hu := hs x hx
    let H := {t | dist (T (R a.1,t)) (d x) < 3*r}
    have hm : MeasurableSet H := measurableSet_lt
      ((hT.comp (measurable_const.prodMk measurable_id)).dist measurable_const) measurable_const
    have he' : given μ f (R a.1,a.2) H ≤ M := by
      obtain ⟨hw,hf'⟩ := co x he
      unfold H
      rw [hd x hx,← hw,← hf']
      exact hu
    refine le_trans (measure_mono_ae ?_) ((ha.2 H hm).le.trans he')
    filter_upwards [ha.1] with z hz
    rintro ⟨hS,hz'⟩
    change dist (T (R a.1,(g z).2)) (d x) < 3*r
    rw [← (co z hz).1,← hd z hS]
    linarith [dist_triangle_right (d z) (d x) y]
  refine le_trans (measure_mono_ae (t := ∅) ?_) (by simp)
  filter_upwards [ha.1] with x hx
  exact fun he ↦ (h ⟨x,he.1,hx,he.2⟩).elim

end CapTransfer

section NoAuxiliary

variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ξ × Ω → Y}

variable {W Λ : Type*} [MeasurableSpace W] [MeasurableSpace Λ] {ν : Measure W}
    [IsProbabilityMeasure ν] {P : Measure Λ} [IsProbabilityMeasure P] {R : W → Ξ}
    {g : Λ → W × Ω} {b : Λ → W × Y}
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
variable [StandardBorelSpace Λ] [Nonempty Λ] [StandardBorelSpace W]

omit [StandardBorelSpace W] in
lemma past_kernel {b : Λ → W} (hb : Measurable b) :
    ∀ᵐ w ∂P.map b, posterior P b id w = posterior P (fun x ↦ (b x,())) id (w,()) := by
  let e : W → W × Unit := fun w ↦ (w,())
  have he : Measurable e := measurable_id.prodMk measurable_const
  let K := posterior P (e ∘ b) id
  change posterior P b id =ᵐ[P.map b] K.comap e he
  apply Kernel.ae_eq_of_compProd_eq
  rw [← joint_posterior measurable_id]
  apply Measure.ext_prod
  intro S U hs hu
  have hx := congrArg (fun m : Measure ((W × Unit) × Λ) ↦ m ((Prod.fst ⁻¹' S) ×ˢ U))
    (joint_posterior (μ := P) (v := e ∘ b) measurable_id)
  dsimp only at hx
  rw [Measure.map_apply ((he.comp hb).prodMk measurable_id) ((measurable_fst hs).prod hu),
    Measure.compProd_apply_prod (measurable_fst hs) hu,← Measure.map_map he hb,
    ← lintegral_indicator (measurable_fst hs),
    lintegral_map ((Kernel.measurable_coe _ hu).indicator (measurable_fst hs)) he] at hx
  rw [Measure.map_apply (hb.prodMk measurable_id) (hs.prod hu),
    Measure.compProd_apply_prod hs hu,← lintegral_indicator hs]
  exact hx.trans (lintegral_congr fun w ↦ by
    by_cases hw : w ∈ S <;> simp [K,e,hw])

theorem given_unit (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ξ) :
    given μ (fun _ ↦ ()) (z,()) = μ := by
  ext S hs
  have he := slice_identity (μ := μ) (f := fun _ ↦ ()) measurable_const z
    (MeasurableSet.univ.prod hs)
  simpa [Measure.map_const,Function.comp_def] using he.symm

end NoAuxiliary

section PrefixOnly

variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ξ × Ω → Y}

variable {W Λ : Type*} [MeasurableSpace W] [MeasurableSpace Λ] {ν : Measure W}
    [IsProbabilityMeasure ν] {P : Measure Λ} [IsProbabilityMeasure P] {R : W → Ξ}
    {g : Λ → W × Ω} {b : Λ → W × Y}
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
variable [StandardBorelSpace Λ] [Nonempty Λ] [StandardBorelSpace W]
variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {T : Ξ × Ω → Z} {r t D η : ℝ} {M : ℝ≥0∞}

omit [StandardBorelSpace Y] [MeasurableSpace Y] in
theorem past_small (hR : Measurable R) (hT : Measurable T)
    (hg : MeasurePreserving g P (ν.prod μ))
    {w : Λ → W} (hw : w = Prod.fst ∘ g) {S : Set Λ} {d : Λ → Z} (hr : 0 < r)
    (hs : ∀ x ∈ S, (R (g x).1,(g x).2) ∈ safe μ (fun _ ↦ ()) T r M)
    (hd : ∀ x ∈ S, d x = T (R (g x).1,(g x).2)) :
    ∀ᵐ a ∂P.map w, ∀ y : Z, posterior P w id a {x ∈ S | d x ∈ ball y r} ≤ M := by
  have hm : Measurable w := hw ▸ measurable_fst.comp hg.measurable
  let e : W → W × Unit := fun a ↦ (a,())
  have he : Measurable e := measurable_id.prodMk measurable_const
  have h := small_fibres (b := e ∘ w) hR measurable_const hT hg (by rw [hw]; rfl) hr hs hd
  rw [← Measure.map_map he hm] at h
  filter_upwards [past_kernel hm,ae_of_ae_map he.aemeasurable h] with a ha hg'
  intro y
  rw [ha]
  apply le_trans _ (hg' y)
  exact measure_mono fun _ hx ↦ ⟨hx.1,(mem_ball.mp hx.2).le⟩

omit [StandardBorelSpace Y] [MeasurableSpace Y] in
theorem projection_large {ξ : Measure Ξ} [IsProbabilityMeasure ξ] (hT : Measurable T)
    (hl : ∀ᵐ x ∂ξ.prod μ, Mesh.Lower μ (fun w ↦ T (x.1,w)) D x.2)
    (ht : 0 < t) (hη : 0 < η) :
    Mesh.Large (ξ.prod μ) (fun n ↦ safe μ (fun _ ↦ ()) T (Mesh.depth t n)
      (mass ((η-D*t)*n))) := by
  apply safe_large measurable_const hT _ ht hη
  filter_upwards [hl] with x hx
  rwa [Local,given_unit]

end PrefixOnly

end Fibres
end
