import Fibres.SmallBalls

/-! # A bound for the cost of deleting mass on conditional fibres -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Fibres
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.CutRecovery

section SwapCenters

variable {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {T : Ω → Z} {S E : Set Ω} {r : ℝ} {b M : ℝ≥0∞}

/-- Count a retained centre against a second sample from the full law.
The reversed order places the restriction on the integrated point. -/
theorem turn (hT : Measurable T) (hS : MeasurableSet S) (hE : MeasurableSet E)
    (h : ∀ z, μ {x ∈ S | dist (T x) z < r} ≤ b)
    (he : ∀ x ∈ E, x ∈ S ∧ M ≤ μ {y | dist (T y) (T x) < r}) :
    M * μ E ≤ b := by
  let A := {z : Ω × Ω | z.1 ∈ S ∧ dist (T z.2) (T z.1) < r}
  have ha : MeasurableSet A := (measurable_fst hS).inter
    (measurableSet_lt ((hT.comp measurable_snd).dist (hT.comp measurable_fst)) measurable_const)
  apply le_trans (b := (μ.prod μ) A)
  · rw [Measure.prod_apply ha,← lintegral_indicator_one hE,
      ← lintegral_const_mul M (measurable_one.indicator hE)]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx,Pi.one_apply,mul_one]
      exact (he x hx).2.trans (measure_mono fun _ hy ↦ ⟨(he x hx).1,hy⟩)
    rw [indicator_of_notMem hx,mul_zero]
    exact zero_le _
  rw [Measure.prod_apply_symm ha]
  apply le_trans (b := ∫⁻ _ : Ω, b ∂μ)
  · apply lintegral_mono
    intro y
    apply le_trans _ (h (T y))
    exact measure_mono fun x hx ↦ ⟨hx.1,(dist_comm _ _).trans_lt hx.2⟩
  simp

end SwapCenters

section FullJoint

variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ξ × Ω → Y}
variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {T : Ξ × Ω → Z} {r t D η : ℝ} {M : ℝ≥0∞}

variable {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℝ≥0∞} {S : Set (Ξ × Ω)}

def key (f : Ξ × Ω → Y) (x : Ξ × Ω) := (x.1,f x)

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y] in
lemma key_m (hf : Measurable f) : Measurable (key f) := measurable_fst.prodMk hf

theorem base_reassembly (hf : Measurable f) :
    (ν.prod μ).map (fun x ↦ (key f x,x.2)) =
      (ν.prod μ).map (key f) ⊗ₘ given μ f := by
  have he := conditional_pair (ν := ν) (μ := μ) measurable_id hf
  have hk : (given μ f).comap (Prod.map id id) (measurable_id.prodMap measurable_id) =
      given μ f := Kernel.ext fun _ ↦ rfl
  rw [hk] at he
  exact he

theorem given_posterior (hf : Measurable f) :
    posterior (ν.prod μ) (key f) Prod.snd =ᵐ[(ν.prod μ).map (key f)] given μ f := by
  apply Kernel.ae_eq_of_compProd_eq
  rw [← joint_posterior measurable_snd]
  exact base_reassembly hf

/-- The restriction is made inside the given law, with the original
base distribution. It may depend on the reference and the entire tail. -/
def Restricted (ν : Measure Ξ) [IsProbabilityMeasure ν] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ξ × Ω → Y) (T : Ξ × Ω → Z)
    (S : Set (Ξ × Ω)) (r : ℝ) (b : ℝ≥0∞) :=
  ∀ᵐ a ∂(ν.prod μ).map (key f), ∀ y : Z,
    posterior (ν.prod μ) (key f) Prod.snd a {w | (a.1,w) ∈ S ∧ dist (T (a.1,w)) y < r} ≤ b

def failed (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ξ × Ω → Y)
    (T : Ξ × Ω → Z) (S : Set (Ξ × Ω)) (r : ℝ) (M : ℝ≥0∞) :=
  {x : (Ξ × Y) × Ω | (x.1.1,x.2) ∈ S ∧
    M < given μ f x.1 {w | dist (T (x.1.1,w)) (T (x.1.1,x.2)) < 3*r}}

theorem failed_m (hT : Measurable T) (hS : MeasurableSet S) :
    MeasurableSet (failed μ f T S r M) := by
  have h : MeasurableSet {a : ((Ξ × Y) × Ω) × Ω |
      dist (T (a.1.1.1,a.2)) (T (a.1.1.1,a.1.2)) < 3*r} :=
    measurableSet_lt ((hT.comp (by fun_prop)).dist (hT.comp (by fun_prop))) measurable_const
  have h₂ := Kernel.measurable_kernel_prodMk_left
    (κ := (given μ f).comap Prod.fst measurable_fst) h
  exact (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hS).inter
    (measurableSet_lt measurable_const h₂)

end FullJoint

section Centers

variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ξ × Ω → Y}
variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {T : Ξ × Ω → Z} {r t D η : ℝ} {M : ℝ≥0∞}

variable {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℝ≥0∞} {S : Set (Ξ × Ω)}

/-- One pays the ratio of the two caps in probability. The second
sample has the complete, unrestricted conditional law. -/
theorem Restricted.cost (H : Restricted ν μ f T S t b)
    (hf : Measurable f) (hT : Measurable T) (hS : MeasurableSet S)
    (hr : 3*r ≤ t) (M : ℝ≥0∞) :
    M * (ν.prod μ) (S ∩ (safe μ f T r M)ᶜ) ≤ b := by
  let E := failed μ f T S r M
  have he : MeasurableSet E := failed_m hT hS
  have hm := key_m hf
  haveI := Measure.isProbabilityMeasure_map (μ := ν.prod μ) hm.aemeasurable
  have hab : (ν.prod μ).map (fun x ↦ (key f x,x.2)) E =
      (ν.prod μ) (S ∩ (safe μ f T r M)ᶜ) := by
    rw [Measure.map_apply (hm.prodMk measurable_snd) he]
    congr 1
    ext x
    simp [E,failed,key,safe]
  rw [← hab,base_reassembly hf,Measure.compProd_apply he,← lintegral_const_mul M
    (Kernel.measurable_kernel_prodMk_left he)]
  apply le_trans (b := ∫⁻ _ : Ξ × Y, b ∂(ν.prod μ).map (key f))
  · apply lintegral_mono_ae
    filter_upwards [H,given_posterior hf] with a ha hp
    rw [hp] at ha
    have hx : Measurable (Prod.mk a.1 : Ω → Ξ × Ω) := measurable_const.prodMk measurable_id
    refine turn (r := 3*r) (S := Prod.mk a.1 ⁻¹' S) (E := Prod.mk a ⁻¹' E) (μ := given μ f a) (T := fun w ↦ T (a.1,w)) (hT.comp hx) (hx hS)
      ((measurable_const.prodMk measurable_id) he) ?_ (fun x h ↦ ⟨h.1,h.2.le⟩)
    intro z
    apply le_trans _ (ha z)
    exact measure_mono fun x h ↦ ⟨h.1,h.2.trans_le hr⟩
  simp

end Centers

section TubePrice

variable {Ξ Ω Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ξ × Ω → Y}
variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {T : Ξ × Ω → Z} {r t D η : ℝ} {M : ℝ≥0∞}

variable {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℝ≥0∞} {S : Set (Ξ × Ω)}
variable {J K : ℝ}

theorem Restricted.bound (H : Restricted ν μ f T S t (mass (-K)))
    (hf : Measurable f) (hT : Measurable T) (hS : MeasurableSet S)
    (hr : 3*r ≤ t) (J : ℝ) :
    (ν.prod μ) (safe μ f T r (mass (-J)))ᶜ ≤
      (ν.prod μ) Sᶜ + mass (J-K) := by
  let E := (safe μ f T r (mass (-J)))ᶜ
  have hi : E ⊆ Sᶜ ∪ (S ∩ E) := fun x hx ↦
    (em (x ∈ S)).elim (fun h ↦ .inr ⟨h,hx⟩) (fun h ↦ .inl h)
  refine (measure_mono hi).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  have h₀ : mass (-J) ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  apply (ENNReal.mul_le_mul_iff_right h₀ ENNReal.ofReal_ne_top).mp
  rw [mass_mul,show -J+(J-K) = -K by ring]
  exact H.cost hf hT hS hr _

lemma rescale {a c : ℝ} (h : a < c) :
    ∀ᶠ n in atTop, 3*Mesh.depth c n ≤ Mesh.depth a n := by
  have ht := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (sub_pos.mpr h))
  filter_upwards [ht.eventually (eventually_ge_atTop 3)] with n hn
  change 3 ≤ exp ((c-a)*n) at hn
  unfold Mesh.depth
  apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
  rw [← exp_add,show (c-a)*n + -c*n = -a*n by ring]

def Tube (ν : Measure Ξ) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ξ × Ω → Y) (T : Ξ × Ω → Z) (t K : ℝ) : Prop :=
  ∃ G : ℕ → Set (Ξ × Ω), Mesh.Large (ν.prod μ) G ∧
    ∀ᶠ n in atTop, Restricted ν μ f T (G n) (Mesh.depth t n) (mass (-K*n))

theorem Tube.centres (H : Tube ν μ f T t K)
    (hf : Measurable f) (hT : Measurable T) (hr : t < r) (hJ : J < K) :
    Mesh.Large (ν.prod μ) (fun n ↦ safe μ f T (Mesh.depth r n) (mass (-J*n))) := by
  obtain ⟨G,hG,h⟩ := H
  refine ⟨fun _ ↦ safe_m hf hT _ _,?_⟩
  have hm := hG.tendsto.add (mass_zero (sub_neg.mpr hJ))
  rw [zero_add] at hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (Eventually.of_forall (fun _ ↦ zero_le _))
  filter_upwards [h,rescale hr] with n hn he
  rw [neg_mul] at hn
  have hu := hn.bound hf hT (hG.measurable _) he (J*n)
  rwa [← sub_mul,← neg_mul] at hu

end TubePrice

end Fibres
end
