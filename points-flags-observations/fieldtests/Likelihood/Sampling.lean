import Likelihood.Cuts

/-! # Changing the conditioning of one prefix on an exact fibre -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Likelihood
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u

section Pairing

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {g : Ω → C}
    {w : Ω → W} {E : Set (Ω × W)} {H : Set W} {S : Set Ω}
    {M K β α : ℝ≥0∞}

variable [MeasurableSingletonClass C]

/-- Bayes's identity without a division, including null reports. -/
theorem balance (hg : Measurable g) (hw : Measurable w) (i : C) (hH : MeasurableSet H) :
    (∫⁻ a in H, posterior μ w id a (cell g i) ∂μ.map w) =
      posterior μ g w i H * μ (cell g i) := by
  have hm := cell_m hg i
  have hi := measurableSet_singleton i
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hg.aemeasurable
  have ht := Mask.posterior_on μ hw (measurable_one.indicator hm) hH
  simp only [lintegral_indicator_one hm,Measure.restrict_apply hm] at ht
  have hj := congrArg (fun P : Measure (C × W) ↦ P ({i} ×ˢ H))
    (joint_posterior (μ := μ) (v := g) hw)
  change (μ.map (fun x ↦ (g x,w x))) ({i} ×ˢ H) = ((μ.map g) ⊗ₘ posterior μ g w) ({i} ×ˢ H) at hj
  rw [Measure.map_apply (hg.prodMk hw) (hi.prod hH),Measure.compProd_apply_prod hi hH,
    lintegral_singleton,Measure.map_apply hg hi] at hj
  exact ht.trans hj

theorem cell_price (hg : Measurable g) (hw : Measurable w) (i : C) (hH : MeasurableSet H)
    (hs : ∀ a ∈ H, 1 ≤ K * posterior μ w id a (cell g i))
    (hl : μ (cell g i) ≤ β) :
    μ.map w H ≤ K * β * posterior μ g w i H := by
  calc
    _ = ∫⁻ _ in H, (1:ℝ≥0∞) ∂μ.map w := by simp
    _ ≤ ∫⁻ a in H, K * posterior μ w id a (cell g i) ∂μ.map w := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hH] with a ha
      exact hs a ha
    _ = K * μ (cell g i) * posterior μ g w i H := by
      rw [lintegral_const_mul _ (Kernel.measurable_coe _ (cell_m hg i)),
        balance hg hw i hH,mul_comm (posterior μ g w i H),mul_assoc]
    _ ≤ _ := mul_le_mul_left (mul_le_mul_right hl _) _

end Pairing

section Paid

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {g : Ω → C}
    {w : Ω → W} {E : Set (Ω × W)} {H : Set W} {S : Set Ω}
    {M K β α : ℝ≥0∞}

variable [MeasurableEq C]

def paid (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → C) (w : Ω → W)
    (K : ℝ≥0∞) (S : Set Ω) (E : Set (Ω × W)) :=
  {z : Ω × W | z.1 ∈ S ∧ z ∈ E ∧ 1 ≤ K * posterior μ w id z.2 (cell g (g z.1))}

omit [StandardBorelSpace W] [Nonempty W] in
lemma paid_m (hg : Measurable g) (hs : MeasurableSet S) (he : MeasurableSet E) :
    MeasurableSet (paid μ g w K S E) := by
  let D := {z : (Ω × W) × Ω | g z.2 = g z.1.1}
  have h : MeasurableSet D :=
    measurableSet_eq_fun (hg.comp measurable_snd)
      ((hg.comp measurable_fst).comp measurable_fst)
  have hm := Kernel.measurable_kernel_prodMk_left
    (κ := (posterior μ w id).comap (Prod.snd : Ω × W → W) measurable_snd) h
  exact (measurable_fst hs).inter (he.inter (measurableSet_le measurable_const
    (measurable_const.mul hm)))

theorem compare_cells (hg : Measurable g) (hw : Measurable w)
    (hs : MeasurableSet S) (he : MeasurableSet E) (K : ℝ≥0∞)
    (hl : ∀ x ∈ S, μ (cell g (g x)) ≤ β) :
    (μ.prod (μ.map w)) (paid μ g w K S E) ≤ K * β * redraw μ hg w E := by
  letI := Measure.isProbabilityMeasure_map (μ := μ) hw.aemeasurable
  have hh := paid_m (μ := μ) (w := w) (K := K) hg hs he
  rw [Measure.prod_apply hh,redraw,Measure.compProd_apply he,← lintegral_const_mul _
    (Kernel.measurable_kernel_prodMk_left he)]
  apply lintegral_mono
  intro x
  simp only [Kernel.comap_apply]
  let H := Prod.mk x ⁻¹' paid μ g w K S E
  by_cases hx : x ∈ S
  · have hm : MeasurableSet H := (measurable_const.prodMk measurable_id) hh
    refine le_trans (cell_price hg hw (g x) hm (fun a ha ↦ ha.2.2) (hl x hx)) ?_
    exact mul_le_mul_right (measure_mono fun a ha ↦ ha.2.1) _
  have hz : H = ∅ := eq_empty_of_forall_notMem (fun _ ha ↦ hx ha.1)
  change μ.map w H ≤ _
  rw [hz,measure_empty]
  exact zero_le _

end Paid

section Substitute

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {g : Ω → C}
    {w : Ω → W} {E : Set (Ω × W)} {H : Set W} {S : Set Ω}
    {M K β α : ℝ≥0∞}

variable [MeasurableEq C] [StandardBorelSpace B] {T : Set Ω} {l : ℝ≥0∞}

/-- Compare two true draws over an exact point to a coarsened experiment.
Only the alternative word pays for the likelihood and the retained cell. -/
theorem substitute (hb : Measurable b) (hw : Measurable w) (hg : Measurable g)
    (hg' : ∀ x y, b x = b y → g x = g y)
    (hs : MeasurableSet S) (ht : MeasurableSet T) (he : MeasurableSet E)
    (hc : Ceiling μ b w T (μ.map w) M)
    (hlist : ∀ a : W, ∃ R : Finset C, R.card ≤ l ∧ ∀ x ∈ S, w x = a → g x ∈ R)
    (hl : ∀ x ∈ S, μ (cell g (g x)) ≤ β) (K : ℝ≥0∞)
    {A : Set (Ω × Ω)}
    (hh : ∀ x ∈ S, ∀ y ∈ S, b x = b y → (y,x) ∈ A → (x,w y) ∈ E) :
    redraw μ hb id A ≤ μ Sᶜ + (μ Sᶜ + l * K⁻¹ + μ Tᶜ) + M * (K * β * redraw μ hg w E) := by
  letI := Measure.isProbabilityMeasure_map (μ := μ) hw.aemeasurable
  let P := redraw μ hb id
  let U := Sᶜ ∪ S ∩ (kept μ w g K)ᶜ ∪ Tᶜ
  have hU : MeasurableSet U := (hs.compl.union (hs.inter (kept_m hw hg K).compl)).union ht.compl
  let D : Set (Ω × Ω) := Prod.snd ⁻¹' Sᶜ ∪ Prod.fst ⁻¹' U
  let Z := {p : Ω × Ω | p.1 ∈ T ∧ (p.2,w p.1) ∈ paid μ g w K S E}
  have ha : A ≤ᵐ[P] (D ∪ Z : Set (Ω × Ω)) := by
    filter_upwards [shared hb] with p hp
    intro h
    by_cases hx : p.2 ∈ S
    · by_cases hy : p.1 ∈ S
      · by_cases ht' : p.1 ∈ T
        · by_cases hK : p.1 ∈ kept μ w g K
          · refine .inr ⟨ht',hx,hh p.2 hx p.1 hy hp h,?_⟩
            change 1 ≤ K * posterior μ w id (w p.1) (cell g (g p.2))
            rw [hg' _ _ hp]
            exact hK
          exact .inl (.inr (.inl (.inr ⟨hy,hK⟩)))
        exact .inl (.inr (.inr ht'))
      exact .inl (.inr (.inl (.inl hy)))
    exact .inl (.inl hx)
  have hD : P D ≤ μ Sᶜ + (μ Sᶜ + l * K⁻¹ + μ Tᶜ) := by
    apply (measure_union_le _ _).trans
    rw [← Measure.map_apply measurable_snd hs.compl,(right_law (μ := μ) hb).map_eq,
      ← Measure.map_apply measurable_fst hU,(left_law (μ := μ) hb).map_eq]
    apply add_le_add le_rfl
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    exact (measure_union_le _ _).trans (add_le_add le_rfl (FirstCut.discard hw hg hs hlist))
  apply (measure_mono_ae ha).trans
  apply (measure_union_le _ _).trans
  exact add_le_add hD ((FirstCut.lift hb hw ht (paid_m hg hs he) hc).trans
    (mul_le_mul_right (compare_cells hg hw hs he K hl) M))

end Substitute

end Likelihood
end
