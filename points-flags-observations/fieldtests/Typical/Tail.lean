import Atlas.Recovery

/-! # A binary divergence bound for rare reports on a high-probability list -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Typical

section Mass

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {K : ℝ}

theorem labels (μ : Measure ℕ) [IsProbabilityMeasure μ] (K : ℝ) :
    ∃ F : Finset ℕ, (F.card : ℝ) ≤ exp K ∧ ∀ a ∉ F, μ.real {a} ≤ exp (-K) := by
  classical
  let S := {a : ℕ | exp (-K) < μ.real {a}}
  have h (F : Finset ℕ) (hf : (F : Set ℕ) ⊆ S) : (F.card : ℝ) ≤ exp K := by
    have hd : (F : Set ℕ).PairwiseDisjoint fun i => ({i} : Set ℕ) :=
      fun _ _ _ _ h => disjoint_singleton.mpr h
    have hle : (F.card : ℝ) * exp (-K) ≤ 1 := by
      calc
        _ = ∑ _i ∈ F, exp (-K) := by simp
        _ ≤ ∑ i ∈ F, μ.real {i} := Finset.sum_le_sum fun i hi =>
          (show exp (-K) < μ.real {i} from hf hi).le
        _ = μ.real (⋃ i ∈ F, ({i} : Set ℕ)) :=
          (measureReal_biUnion_finset hd (fun _ _ => measurableSet_singleton _)).symm
        _ ≤ _ := measureReal_le_one
    rwa [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at hle
  have hS : S.Finite := by
    by_contra hn
    obtain ⟨n,hn'⟩ := exists_nat_gt (exp K)
    obtain ⟨F,hf,hc⟩ := (show S.Infinite from hn).exists_subset_card_eq n
    have he := h F hf
    rw [hc] at he
    exact hn'.not_ge he
  refine ⟨hS.toFinset,h _ (by simp),?_⟩
  intro a ha
  exact le_of_not_gt fun h' => ha (hS.mem_toFinset.mpr h')

theorem light_mass {S : Set ℕ} {N : Finset ℕ} {b : ℝ}
    (hs : S ⊆ N) (hb : (N.card:ℝ) ≤ exp b)
    (h : ∀ i ∈ S, μ.real {i} ≤ exp (-K)) : μ.real S ≤ exp (b-K) := by
  calc
    _ ≤ μ.real (⋃ i ∈ N, (S ∩ {i})) :=
      measureReal_mono (fun i hi => mem_iUnion₂.mpr ⟨i,hs hi,hi,rfl⟩) (measure_ne_top _ _)
    _ ≤ ∑ i ∈ N, μ.real (S ∩ {i}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ N, exp (-K) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ S
      · exact (measureReal_mono inter_subset_right).trans (h i hi)
      rw [show S ∩ {i} = ∅ from Set.eq_empty_iff_forall_notMem.mpr
        (fun x hx => hi (hx.2 ▸ hx.1)),measureReal_empty]
      exact (exp_pos _).le
    _ = (N.card:ℝ) * exp (-K) := by simp
    _ ≤ _ := by rw [sub_eq_add_neg,exp_add]; exact mul_le_mul_of_nonneg_right hb (exp_pos _).le

end Mass

section Sections

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

variable {Ω Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → ℕ} {y : Ω → Y} {S : Set Ω} {b K : ℝ}
/-- Bounds on the possible labels on each fibre. There is no measurable
choice or computable enumeration of the finite sets in this hypothesis. -/
def Short (S : Set Ω) (d : Ω → ℕ) (y : Ω → Y) (b : ℝ) : Prop :=
  ∀ z, ∃ F : Finset ℕ, (F.card : ℝ) ≤ exp b ∧
    ∀ w ∈ S, y w = z → d w ∈ F

def accepted (μ : Measure Ω) [IsProbabilityMeasure μ] (d : Ω → ℕ) (y : Ω → Y)
    (S : Set Ω) (F : Finset ℕ) : Set (ℕ × Y) :=
  {t | t.1 ∉ F ∧ 0 < posterior μ y id t.2 (S ∩ d ⁻¹' {t.1})}

omit [StandardBorelSpace Y] in
theorem measurable_accept (μ : Measure Ω) [IsProbabilityMeasure μ] (y : Ω → Y)
    (hd : Measurable d) (hS : MeasurableSet S) (F : Finset ℕ) :
    MeasurableSet (accepted μ d y S F) := by
  let T (i : ℕ) := {z | 0 < posterior μ y id z (S ∩ d ⁻¹' {i})}
  have hT (i) : MeasurableSet (T i) :=
    measurableSet_lt measurable_const ((posterior μ y id).measurable_coe
      (hS.inter (hd (measurableSet_singleton i))))
  have he : accepted μ d y S F = ⋃ i : ℕ, ⋃ (_ : i ∉ F), ({i} : Set ℕ) ×ˢ T i := by
    ext ⟨i,z⟩
    simp [accepted,T]
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    (measurableSet_singleton _).prod (hT _)

omit [StandardBorelSpace Y] in
theorem accept_ae (μ : Measure Ω) [IsProbabilityMeasure μ] (hy : Measurable y)
    (hd : Measurable d) (hS : MeasurableSet S) (F : Finset ℕ) :
    ∀ᵐ w ∂μ, w ∈ S → d w ∉ F → (d w,y w) ∈ accepted μ d y S F := by
  have hm : MeasurableSet {t : Y × Ω | t.2 ∈ S → d t.2 ∉ F →
      (d t.2,t.1) ∈ accepted μ d y S F} := by
    simp only [imp_iff_not_or]
    exact (measurable_snd hS).compl.union
      ((measurable_snd (hd (F.measurableSet.compl))).compl.union
        (((hd.comp measurable_snd).prodMk measurable_fst) (measurable_accept μ y hd hS F)))
  apply (ae_map_iff (μ := μ) (hy.prodMk measurable_id).aemeasurable hm).mp
  rw [joint_posterior measurable_id, Measure.ae_compProd_iff hm]
  filter_upwards with z
  let ν := posterior μ y id z
  have h (i : ℕ) : ∀ᵐ w ∂ν, w ∈ S ∩ d ⁻¹' {i} → 0 < ν (S ∩ d ⁻¹' {i}) := by
    by_cases hp : 0 < ν (S ∩ d ⁻¹' {i})
    · exact ae_of_all _ fun _ _ => hp
    rw [ae_iff]
    exact measure_mono_null (fun _ hw => (Classical.not_imp.mp hw).1) (nonpos_iff_eq_zero.mp (le_of_not_gt hp))
  filter_upwards [ae_all_iff.mpr h] with w hw
  exact fun hs hf => ⟨hf,hw (d w) ⟨hs,rfl⟩⟩

end Sections

section Null

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

variable {Ω Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → ℕ} {y : Ω → Y} {S : Set Ω} {b K : ℝ}
theorem posterior_here (μ : Measure Ω) [IsProbabilityMeasure μ] (hy : Measurable y) :
    ∀ᵐ z ∂μ.map y, ∀ᵐ w ∂posterior μ y id z, y w = z := by
  letI := upgradeStandardBorel Y
  have h : ∀ᵐ t ∂μ.map y ⊗ₘ posterior μ y id, y t.2 = t.1 := by
    rw [← joint_posterior measurable_id]
    apply (ae_map_iff (hy.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hy.comp measurable_snd) measurable_fst)).mpr
    exact ae_of_all _ fun _ => rfl
  exact Measure.ae_ae_of_ae_compProd h

/-- The measurable support selected via the posterior is no larger than
the possibly nonmeasurable list. Test it against independent marginals. -/
theorem Short.independent (h : Short S d y b)
    (hd : Measurable d) (hy : Measurable y) (hS : MeasurableSet S)
    {F : Finset ℕ} (hf : ∀ i ∉ F, (μ.map d).real {i} ≤ exp (-K)) :
    ((μ.map d).prod (μ.map y)).real (accepted μ d y S F) ≤ exp (b-K) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hd.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hy.aemeasurable
  have hm := measurable_accept μ y hd hS F
  have hle : ((μ.map d).prod (μ.map y)) (accepted μ d y S F) ≤ ENNReal.ofReal (exp (b-K)) := by
    rw [Measure.prod_apply_symm hm]
    have hc : (∫⁻ _z, ENNReal.ofReal (exp (b-K)) ∂μ.map y) =
        ENNReal.ofReal (exp (b-K)) := by rw [lintegral_const,measure_univ,mul_one]
    refine le_trans ?_ hc.le
    apply lintegral_mono_ae
    filter_upwards [posterior_here μ hy] with z hz
    obtain ⟨N,hN,hN'⟩ := h z
    let T := (fun i => (i,z)) ⁻¹' accepted μ d y S F
    have ht : T ⊆ N := by
      intro i hi
      have hi' : 0 < posterior μ y id z (S ∩ d ⁻¹' {i}) := hi.2
      by_contra h'
      apply hi'.ne'
      rw [ae_iff] at hz
      refine measure_mono_null ?_ hz
      intro w hw
      exact fun he => h' (show i ∈ N by
        have hwi : d w = i := hw.2
        rw [← hwi]
        exact hN' w hw.1 he)
    have hv := light_mass (μ := μ.map d) (K := K) ht hN (fun i hi => hf i hi.1)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).mpr hv
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).mp hle

end Null

section Tail

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

variable {Ω Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → ℕ} {y : Ω → Y} {S : Set Ω} {b K : ℝ}
theorem binary_bound {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : Set X} {b K R : ℝ} (hm : MeasurableSet D)
    (hR : 0 ≤ R) (hi : klDiv P Q ≤ ENNReal.ofReal R)
    (hq : Q.real D ≤ exp (b-K)) (hb : b < K) :
    P.real D ≤ (R+log 2)/(K-b) := by
  apply (le_div_iff₀ (sub_pos.mpr hb)).2
  rcases lt_or_eq_of_le (show 0 ≤ P.real D from measureReal_nonneg) with hp|hp
  · have ht := hi.trans_lt ENNReal.ofReal_lt_top
    have h := exp_le_exp.mp ((PairCost.success ht.ne hm hp).trans hq)
    have hk := (ENNReal.le_ofReal_iff_toReal_le ht.ne hR).mp hi
    linarith only [(div_le_iff₀ hp).mp h,hk,Real.binEntropy_le_log_two (p := P.real D)]
  rw [← hp,zero_mul]
  exact add_nonneg hR (log_nonneg (by norm_num))

/-- A short list on mass 1-e forces an essentially finite marginal
alphabet. The conclusion does not assume finite report entropy. -/
theorem Short.cut (h : Short S d y b) (hS : MeasurableSet S)
    (hd : Measurable d) (hy : Measurable y)
    {R : ℝ} (hR : 0 ≤ R) (hi : Probe.info μ d y ≤ ENNReal.ofReal R) (hb : b < K) :
    ∃ F : Finset ℕ, (F.card : ℝ) ≤ exp K ∧
      μ.real {w | d w ∉ F} ≤ μ.real Sᶜ + (R+log 2)/(K-b) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hd.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hy.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (hd.prodMk hy).aemeasurable
  obtain ⟨F,hF,hf⟩ := labels (μ.map d) K
  let E := accepted μ d y S F
  let f (w : Ω) := (d w,y w)
  have he := measurable_accept μ y hd hS F
  have hk : (μ.map f).real E ≤ (R + log 2)/(K-b) :=
    binary_bound he hR hi (h.independent hd hy hS hf) hb
  have hle : {w | d w ∉ F} ≤ᵐ[μ] (Sᶜ ∪ (f ⁻¹' E) : Set Ω) := by
    filter_upwards [accept_ae μ hy hd hS F] with w hw
    intro hn
    by_cases hs : w ∈ S
    · exact Or.inr (hw hs hn)
    exact Or.inl hs
  have hmf : (μ.map f).real E = μ.real (f ⁻¹' E) := by
    unfold Measure.real
    rw [Measure.map_apply (hd.prodMk hy) he]
  refine ⟨F,hF,?_⟩
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle)).trans
  exact (measureReal_union_le _ _).trans (add_le_add le_rfl (hmf.symm.le.trans hk))

end Tail

end LocalTest.Masked.Typical
end
