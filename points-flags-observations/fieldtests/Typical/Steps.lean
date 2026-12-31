import Typical.Tight

/-! # A vanishing weak tail at the double logarithmic scale -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Typical
open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

section Growth

variable {A I G : Type*} [MeasurableSpace A] [Fintype I] [LinearOrder I]
    [Group G] {g : G → Basis I} {p : Measure A} [IsProbabilityMeasure p]
    {L : A → G}
theorem linear {δ : ℝ} (hd : 0 < δ) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, n*K ≤ exp (n*δ) := by
  filter_upwards [grows (half_pos hd) (K/(δ/2))] with n hn
  have he : (n:ℝ)*(δ/2) ≤ exp (n*(δ/2)) := by linarith [add_one_le_exp (n*(δ/2))]
  rw [show (n:ℝ)*δ = n*(δ/2)+n*(δ/2) by ring,exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_comm]
  exact (div_le_iff₀ (half_pos hd)).mp hn

theorem envelope {ε : ℝ} (he : 0 < ε) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((d:ℝ)*exp (exp (n*(ε/2))))^n ≤ exp (exp (n*ε)) := by
  filter_upwards [linear (half_pos he) 2,grows (half_pos he) d] with n hn hd
  let a := exp (n*(ε/2))
  have hh : (d:ℝ) ≤ exp a := hd.trans (by linarith [add_one_le_exp a])
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hh (exp_pos a).le) n).trans ?_
  rw [← exp_add,← exp_nat_mul,exp_le_exp,show exp (n*ε) = a*a by
    unfold a; rw [← exp_add];congr 1;ring]
  rw [← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (exp_pos _).le

theorem product_size (hg : Lifts g) {b : ℝ} {s : List G}
    (h : ∀ a ∈ s, Fits b 1 (g a)) :
    Fits ((Fintype.card I * b)^s.length) 1 (g s.prod) := by
  induction s with
  | nil =>
    simp only [List.prod_nil,hg.one,List.length_nil,pow_zero,Fits,inv_one,mul_one,Units.val_one]
    have hh : Bound (1 : Square I) 1 := by
      intro i j
      rw [Matrix.one_apply]
      split <;> norm_num
    exact ⟨hh,hh⟩
  | cons a s ih =>
    have hh := hg.translate a (show Fits _ (g 1) (g s.prod) by
      rw [hg.one]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    rw [mul_one] at hh
    rw [List.length_cons,List.prod_cons,pow_succ',mul_assoc]
    exact concatenate (h a List.mem_cons_self) hh

end Growth

section Weak

variable {A I G : Type*} [MeasurableSpace A] [Fintype I] [LinearOrder I]
    [Group G] {g : G → Basis I} {p : Measure A} [IsProbabilityMeasure p]
    {L : A → G}
/-- Vanishing weak first-moment tail in the height variable. -/
def Light (p : Measure A) (h : A → ℝ) : Prop :=
  ∀ δ σ : ℝ, 0 < δ → 0 < σ → ∀ᶠ n : ℕ in atTop,
    n*p.real {a | n*δ < h a} ≤ σ

theorem light_of_integrable {h : A → ℝ} (hm : Measurable h) (hi : Integrable h p) :
    Light p h := by
  intro δ σ hd hs
  let B (n : ℕ) := {a | n*δ < h a}
  have hB (n) : MeasurableSet (B n) := measurableSet_lt measurable_const hm
  have ha : Antitone B := by
    intro n m hnm a h'
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) hd.le).trans_lt h'
  have he : ⋂ n, B n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha'
    obtain ⟨n,hn⟩ := exists_nat_gt (h a/δ)
    exact ((div_lt_iff₀ hd).mp hn).asymm (mem_iInter.mp ha' n)
  have ht := tendsto_measure_iInter_atTop (μ := p) (fun n => (hB n).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at ht
  filter_upwards [(hi.tendsto_setIntegral_nhds_zero ht).eventually
    (gt_mem_nhds (mul_pos hs hd))] with n hn
  have hh := setIntegral_ge_of_const_le (hB n) (measure_ne_top p _)
    (f := h) (c := n*δ) (fun a ha' => le_of_lt ha') hi.integrableOn
  rw [smul_eq_mul,mul_left_comm,← mul_assoc] at hh
  exact le_of_mul_le_mul_right (hh.trans (le_of_lt hn)) hd

theorem Light.maximum {h : A → ℝ} (hh : Light p h) (hm : Measurable h)
    {δ : ℝ} (hd : 0 < δ) :
    Likely (iid p) fun n w => ∀ i : Fin n, h (takeWord n w i) ≤ n*δ := by
  intro σ hs
  filter_upwards [hh δ σ hd hs] with n hn
  let B := {a | n*δ < h a}
  have hB : MeasurableSet B := measurableSet_lt measurable_const hm
  have he (i : Fin n) : MeasurePreserving (fun w => takeWord n w i) (iid p) p := by
    have ht : MeasurePreserving first (iid p) p := ⟨measurable_first,first_law p⟩
    simpa [Function.comp_def,first,tailSeq,takeWord] using ht.comp (shift_law p i.val)
  let E (i : Fin n) := (fun w => takeWord n w i) ⁻¹' B
  have hf (i) : MeasurableSet (E i) := (he i).measurable hB
  refine ⟨(⋃ i, E i)ᶜ,(MeasurableSet.iUnion hf).compl,?_,?_⟩
  · rw [compl_compl]
    refine (measureReal_iUnion_fintype_le E).trans ?_
    have he' (i) : (iid p).real (E i) = p.real B := (he i).measureReal_preimage hB.nullMeasurableSet
    simp only [he',Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact hn
  intro w hw i
  exact le_of_not_gt fun e => hw (mem_iUnion.mpr ⟨i,e⟩)

end Weak

section Height

variable {A I G : Type*} [MeasurableSpace A] [Fintype I] [LinearOrder I]
    [Group G] {g : G → Basis I} {p : Measure A} [IsProbabilityMeasure p]
    {L : A → G}
def Walk (g : G → Basis I) (L : A → G) (n : ℕ) : (Fin n → A) → Basis I :=
  g ∘ position L

/-- An envelope h is measured on a double logarithmic scale,
simultaneously for the matrices and their inverses. -/
def LightSteps (p : Measure A) (g : G → Basis I) (L : A → G) : Prop :=
  ∃ h : A → ℝ, Measurable h ∧ Light p h ∧
    ∀ᵐ a ∂p, Fits (exp (exp (h a))) 1 (g (L a))

theorem LightSteps.budget (h : LightSteps p g L) (hg : Lifts g) :
    Budget p (Walk g L) := by
  obtain ⟨f,hm,hl,hf⟩ := h
  intro ε he
  let S := {a | Fits (exp (exp (f a))) 1 (g (L a))}
  have hs : Likely (iid p) (fun n w => takeWord n w ∈ words S n) :=
    (Controlled.of_ae (fun n => words_ae (T := S) hf n)).likely
      (fun _ _ => Eventually.of_forall fun _ _ h' => h')
  apply (hs.both (hl.maximum hm (half_pos he))).mono
  filter_upwards [envelope he (Fintype.card I)] with n hn
  rintro w ⟨hw,hb⟩
  apply Fits.weaken _ hn
  unfold Walk Function.comp position
  have h' : ∀ a ∈ List.ofFn (L ∘ takeWord n w),
      Fits (exp (exp (n*(ε/2)))) 1 (g a) := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (show Fits _ 1 (g (L (takeWord n w i))) from hw i).weaken
      (exp_le_exp.mpr (exp_le_exp.mpr (hb i)))
  simpa only [List.length_ofFn] using product_size hg h'

end Height

end LocalTest.Masked.Typical
end
