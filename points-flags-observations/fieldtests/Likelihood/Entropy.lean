import Likelihood.Directions

/-! # Information loss when reporting a fixed grid cell -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Likelihood
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u

section RecordSplit

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {g : Ω → C}
    {w : Ω → W} {E : Set (Ω × W)} {H : Set W} {S : Set Ω}
    {M K β α : ℝ≥0∞}

variable [StandardBorelSpace C] [StandardBorelSpace B] [Nonempty B] {f : B → C}

omit [StandardBorelSpace Ω] [Nonempty Ω] [Nonempty W] in
/-- Chain rule with no finiteness assumption on the alphabets. -/
theorem report_split (hb : Measurable b) (hw : Measurable w) (hf : Measurable f) :
    klDiv (μ.map (fun x ↦ (b x,w x))) ((μ.map b).prod (μ.map w)) =
      klDiv (μ.map (fun x ↦ (f (b x),w x))) ((μ.map (f ∘ b)).prod (μ.map w)) +
        excess μ (f ∘ b) w b := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hw.aemeasurable
  have hx := refine_factor (μ := μ) (v := f ∘ b) hb hw hf (ae_of_all _ (fun _ ↦ rfl))
    (Kernel.const C (μ.map w))
  rw [given_gap hb] at hx
  have hk : (Kernel.const C (μ.map w)).comap f hf = Kernel.const B (μ.map w) := by
    ext x s
    rw [Kernel.comap_apply,Kernel.const_apply,Kernel.const_apply]
  rw [hk,given,given,Measure.compProd_const,Measure.compProd_const] at hx
  exact hx

end RecordSplit

section GoodBet

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {g : Ω → C}
    {w : Ω → W} {E : Set (Ω × W)} {H : Set W} {S : Set Ω}
    {M K β α : ℝ≥0∞}

variable [MeasurableEq C]

/-- This event is observable from the prefix and the report alone. -/
def wins (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → C) (w : Ω → W)
    (K β : ℝ≥0∞) :=
  {z : C × W | μ (cell g z.1) ≤ β ∧ 1 ≤ K * posterior μ w id z.2 (cell g z.1)}

omit [StandardBorelSpace W] [Nonempty W] in
lemma wins_m (hg : Measurable g) : MeasurableSet (wins μ g w K β) := by
  let D := {z : (C × W) × Ω | g z.2 = z.1.1}
  have hd : MeasurableSet D := measurableSet_eq_fun (hg.comp measurable_snd)
    (measurable_fst.comp measurable_fst)
  have h := Kernel.measurable_kernel_prodMk_left
    (κ := (posterior μ w id).comap (Prod.snd : C × W → W) measurable_snd) hd
  have h' := Kernel.measurable_kernel_prodMk_left (κ := Kernel.const (C × W) μ) hd
  simp only [Kernel.const_apply] at h'
  exact (measurableSet_le h' measurable_const).inter (measurableSet_le measurable_const
    (measurable_const.mul h))

theorem independent_wins (hg : Measurable g) (hw : Measurable w) (K β : ℝ≥0∞) :
    ((μ.map g).prod (μ.map w)) (wins μ g w K β) ≤ K * β := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hg.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hw.aemeasurable
  have hm : MeasurableSet (wins μ g w K β) := wins_m hg
  rw [Measure.prod_apply hm]
  apply le_trans (b := ∫⁻ _ : C, K * β ∂(μ.map g))
  · apply lintegral_mono
    intro i
    let S := Prod.mk i ⁻¹' wins μ g w K β
    have hs : MeasurableSet S := (measurable_const.prodMk measurable_id) hm
    rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
    · change μ.map w S ≤ _
      rw [h,measure_empty]
      exact zero_le _
    refine (cell_price hg hw i hs (fun x hx ↦ hx.2) ha.1).trans ?_
    exact (mul_le_mul_right prob_le_one _).trans_eq (mul_one _)
  simp

end GoodBet

section ResidualCost

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set X} {a s η : ℝ} {n : ℕ} {R : ℝ≥0∞}

open FlagRecovery.Decoder.PairCost LocalTest.Masked.FirstCut

/-- A test of prior probability at most exp(-a), with no sign restriction. -/
theorem prior_cost (hf : klDiv P Q ≠ ⊤)
    (hm : MeasurableSet A) (hQ : Q A ≤ mass (-a)) :
    P.real A * a ≤ (klDiv P Q).toReal + log 2 := by
  rcases lt_or_eq_of_le (show 0 ≤ P.real A from measureReal_nonneg) with hp|hp
  · have he : Q.real A ≤ exp (-a) :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (exp_pos _).le).mp hQ
    have h := exp_le_exp.mp ((PairCost.success hf hm hp).trans he)
    linarith only [(div_le_iff₀ hp).mp h,Real.binEntropy_le_log_two (p := P.real A)]
  rw [← hp,zero_mul]
  exact add_nonneg ENNReal.toReal_nonneg (log_nonneg (by norm_num))

theorem leftover (hm : MeasurableSet A) (hs : 0 ≤ s) (hη : 0 ≤ η)
    (hQ : Q A ≤ mass (-((s-3*η)*n))) (hr : klDiv P Q + R = n • ENNReal.ofReal s) :
    R.toReal ≤ P.real Aᶜ * s * n + 3 * η * n + log 2 := by
  have hf : klDiv P Q + R ≠ ⊤ := by
    rw [hr,nsmul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  obtain ⟨h₁,h₂⟩ := ENNReal.add_ne_top.mp hf
  have he := congrArg ENNReal.toReal hr
  rw [ENNReal.toReal_add h₁ h₂,nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hs] at he
  rw [probReal_compl_eq_one_sub hm]
  have hm' : P.real A ≤ 1 := by
    simpa using measureReal_mono (μ := P) (subset_univ A)
  linarith only [he,prior_cost h₁ hm hQ,
    mul_le_mul_of_nonneg_right hm' (show 0 ≤ 3 * η * n by positivity)]

end ResidualCost

section Cells

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {g : Ω → C}
    {w : Ω → W} {E : Set (Ω × W)} {H : Set W} {S : Set Ω}
    {M K β α : ℝ≥0∞}

variable [MeasurableEq C] {l : ℝ≥0∞}

/-- A set with a small unconditional probability for every report and
a short list on each prefix. No choice of a list is part of the record. -/
structure Cells (μ : Measure Ω) (g : Ω → C) (w : Ω → W)
    (S : Set Ω) (l β : ℝ≥0∞) : Prop where
  measurable : MeasurableSet S
  list : ∀ a : W, ∃ R : Finset C, R.card ≤ l ∧ ∀ x ∈ S, w x = a → g x ∈ R
  light : ∀ x ∈ S, μ (cell g (g x)) ≤ β

omit [Nonempty W] in
theorem Cells.failure (H : Cells μ g w S l β) (hg : Measurable g) (hw : Measurable w)
    (K : ℝ≥0∞) (hf : l * K⁻¹ ≠ ⊤) :
    (μ.map (fun x ↦ (g x,w x))).real (wins μ g w K β)ᶜ ≤
      μ.real Sᶜ + (l * K⁻¹).toReal := by
  have hm : MeasurableSet (wins μ g w K β) := wins_m hg
  let D := S ∩ (kept μ w g K)ᶜ
  have hd : μ D ≤ l * K⁻¹ := FirstCut.discard hw hg H.measurable H.list
  have he : (fun x ↦ (g x,w x)) ⁻¹' (wins μ g w K β)ᶜ ⊆ Sᶜ ∪ D := by
    intro x hx
    by_cases hs : x ∈ S
    · exact Or.inr ⟨hs,fun hh ↦ hx ⟨H.light x hs,hh⟩⟩
    exact Or.inl hs
  unfold Measure.real
  rw [Measure.map_apply (hg.prodMk hw) hm.compl]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono he)).trans ?_
  apply (measureReal_union_le _ _).trans
  exact add_le_add le_rfl (ENNReal.toReal_mono hf hd)

end Cells

section ColumnBill

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ω B C W V : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace V]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {g : Ω → C}
    {w : Ω → W} {E : Set (Ω × W)} {H : Set W} {S : Set Ω}
    {M K β α : ℝ≥0∞}

variable [StandardBorelSpace C] [StandardBorelSpace B] [Nonempty B]
    {f : B → C} {s t η : ℝ} {n : ℕ}

/-- A single-scale bound for the information lost in reporting a cell.
It holds for arbitrary laws of the exact point and word. -/
theorem column_bound (hb : Measurable b) (hw : Measurable w) (hf : Measurable f)
    (H : Cells μ (f ∘ b) w S (mass ((t+η)*n)) (mass ((η-(s+t))*n)))
    (h : klDiv (μ.map (fun x ↦ (b x,w x))) ((μ.map b).prod (μ.map w)) =
      n • ENNReal.ofReal s)
    (hs : 0 ≤ s) (hη : 0 ≤ η) :
    (excess μ (f ∘ b) w b).toReal ≤
      (μ.real Sᶜ + exp (-η*n)) * s * n + 3 * η * n + log 2 := by
  letI := upgradeStandardBorel C
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (hf.comp hb).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hw.aemeasurable
  haveI : IsProbabilityMeasure (μ.map (fun x ↦ (f (b x),w x))) :=
    Measure.isProbabilityMeasure_map ((hf.comp hb).prodMk hw).aemeasurable
  let K := mass ((t+2*η)*n)
  let β := mass ((η-(s+t))*n)
  have hk := independent_wins (μ := μ) (hf.comp hb) hw K β
  have he : K * β = mass (-((s-3*η)*n)) := by
    unfold K β
    rw [mass_mul]
    congr 1
    ring
  rw [he] at hk
  have h' := leftover (wins_m (hf.comp hb)) hs hη hk ((report_split hb hw hf).symm.trans h)
  have hu := H.failure (hf.comp hb) hw (mass ((t+2*η)*n))
    (by rw [cancel_list]; exact ENNReal.ofReal_ne_top)
  rw [cancel_list,show (mass (-η*n)).toReal = exp (-η*n) from
    ENNReal.toReal_ofReal (exp_pos _).le] at hu
  exact h'.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu hs) (Nat.cast_nonneg _)) le_rfl) le_rfl)

end ColumnBill

end Likelihood
end
