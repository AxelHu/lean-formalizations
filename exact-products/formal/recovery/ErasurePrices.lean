import DivergenceProbes
import ConditionalEntropy
import BranchInformation
import FairLetters

/-! ### EraseAtomPrice -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.PositionTail

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z}
    {B : Set Y} {E : Set Ω} {S : Set Z} {q : ℝ≥0∞}

/-- If an atom has probability at least exp(-b), the cost of using that
atom instead of the law is at most b. This includes b = 0. -/
lemma atom_upper [MeasurableSingletonClass Ω] {b : ℝ} {x : Ω}
    (h : ENNReal.ofReal (exp (-b)) ≤ μ {x}) :
    klDiv (Measure.dirac x) μ ≤ ENNReal.ofReal b := by
  apply KLTest.Bounds.div_le
  intro f hf K hK
  rw [integral_dirac]
  have he : Integrable (fun u ↦ exp (f u)) μ :=
    Integrable.of_bound hf.exp.aestronglyMeasurable (exp K) <| ae_of_all μ fun y ↦ by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (hK y))
  have h1 : exp (-b) ≤ μ.real {x} := by
    rw [measureReal_def,← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact h
  have hu : μ.real {x} * exp (f x) ≤ ∫ z, exp (f z) ∂μ := by
    have hi := (integrable_const (μ := μ) (exp (f x))).indicator (measurableSet_singleton x)
    convert integral_mono hi he (fun z ↦ ?_) using 1
    · rw [integral_indicator_const _ (measurableSet_singleton x),smul_eq_mul]
    by_cases hz : z = x
    · subst z; simp
    simp [hz,(exp_pos _).le]
  have h2 := (mul_le_mul_of_nonneg_right h1 (exp_pos (f x)).le).trans hu
  rw [← Real.exp_add] at h2
  linarith only [h2,Real.add_one_le_exp (-b + f x)]

end FlagRecovery.Erasure
end

/-! ### ErasePrices -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z}
    {B : Set Y} {E : Set Ω} {S : Set Z} {q : ℝ≥0∞}

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace Z]
    {r : Measure X} [IsProbabilityMeasure r]

lemma conditional_upper (P Q : Kernel X Z) [IsMarkovKernel P] [IsMarkovKernel Q]
    {c : X → ℝ≥0∞} (h : ∀ᵐ x ∂r, klDiv (P x) (Q x) ≤ c x ∧ c x ≠ ∞) :
    klDiv (r ⊗ₘ P) (r ⊗ₘ Q) ≤ ∫⁻ x, c x ∂r := by
  have ha : r ⊗ₘ P ≪ r ⊗ₘ Q := by
    refine Measure.AbsolutelyContinuous.mk fun s hs ht ↦ ?_
    rw [measure_eq_zero_iff_ae_notMem, Measure.ae_compProd_iff hs.compl] at ht ⊢
    filter_upwards [ht,h] with x hx hu
    exact (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top hu.2 hu.1)).1.ae_le hx
  rw [conditional_kl ha]
  exact lintegral_mono_ae (h.mono fun _ hx ↦ hx.1)

variable [Nonempty Z]

lemma entropy_price [MeasurableEq Z] (hv : Measurable v) (hg : Measurable g)
    {c : Y → ℝ} (hc : Measurable c)
    (h : ∀ᵐ w ∂μ, ENNReal.ofReal (exp (-c (v w))) ≤ posterior μ v g (v w) {g w}) :
    entropy μ v g ≤ ∫⁻ w, ENNReal.ofReal (c (v w)) ∂μ := by
  let a := fun w ↦ (v w,g w)
  have ha : Measurable a := hv.prodMk hg
  haveI := Measure.isProbabilityMeasure_map ha.aemeasurable (μ := μ)
  let P : Kernel (Y × Z) Z := Kernel.deterministic Prod.snd measurable_snd
  let Q : Kernel (Y × Z) Z := (posterior μ v g).comap Prod.fst measurable_fst
  have he : (μ.map a ⊗ₘ P) = μ.map (fun x ↦ ((v x,g x),g x)) := by
    unfold P
    rw [Measure.compProd_deterministic measurable_snd, Measure.map_map (by fun_prop) ha]
    rfl
  change klDiv _ (μ.map a ⊗ₘ Q) ≤ _
  rw [← he,← lintegral_map (show Measurable (fun y : Y × Z ↦ ENNReal.ofReal (c y.1))
    from (hc.comp measurable_fst).ennreal_ofReal) ha]
  apply conditional_upper
  have hx : Measurable (fun u : Y × Z ↦ Q u {u.2}) := by
    let S := {w : (Y × Z) × Z | w.2 = w.1.2}
    have hs : MeasurableSet S := measurableSet_eq_fun measurable_snd measurable_fst.snd
    have hq (u : Y × Z) : Q u {u.2} = ∫⁻ z, S.indicator 1 (u,z) ∂Q u := by
      have eq : (fun z ↦ S.indicator (1 : (Y × Z) × Z → ℝ≥0∞) (u,z)) =
          ({u.2} : Set Z).indicator 1 := by
        funext z
        by_cases h : z = u.2 <;> simp [S,indicator,h]
      rw [eq,lintegral_indicator_one (measurableSet_singleton _)]
    simp_rw [hq]
    exact (measurable_one.indicator hs).lintegral_kernel_prod_right'
  have hm : ∀ᵐ y ∂μ.map a, ENNReal.ofReal (exp (-c y.1)) ≤ Q y {y.2} :=
    (ae_map_iff ha.aemeasurable (measurableSet_le
      (hc.comp measurable_fst).neg.exp.ennreal_ofReal hx)).mpr h
  filter_upwards [hm] with y hy
  exact ⟨atom_upper hy,ENNReal.ofReal_ne_top⟩

end FlagRecovery.Erasure
end

/-! ### EraseBudget -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Erasure

open MeasureTheory
open scoped ENNReal
open FlagRecovery.Decoder FlagRecovery.Barrier.Address

namespace Kit

variable {A : Type*} (K : Kit A)


open FlagRecovery.PositionTail PairCost

variable [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {B : Set (ℕ → Bool)}

lemma budget [Nonempty A] (he : K.equal_mass p) (hB : MeasurableSet B) :
    entropy (iid p) (K.showAt B) (fun w ↦ w 0) ≤
      ENNReal.ofReal (log 2) * iid p (hidden K.width K.candidate B) := by
  let c := (markedView (A := A) B).indicator (fun _ ↦ log (2 : ℝ))
  have hc : Measurable c := measurable_const.indicator (view_event hB)
  have hx : ∀ᵐ w ∂iid p, ENNReal.ofReal (exp (-c (K.showAt B w))) ≤
      posterior (iid p) (K.showAt B) (fun w ↦ w 0) (K.showAt B w) {w 0} := by
    filter_upwards [K.signals he hB] with w hw
    by_cases h : K.showAt B w ∈ markedView B
    · rw [if_pos h] at hw
      unfold c
      rw [indicator_of_mem h,exp_neg,Real.exp_log (by norm_num),ENNReal.ofReal_inv_of_pos
        (by norm_num)]
      norm_num only [ENNReal.ofReal_ofNat]
      exact hw
    rw [if_neg h] at hw
    simpa [c,h] using hw
  refine (entropy_price (K.show_map hB) (measurable_pi_apply 0) hc hx).trans ?_
  have ht : (fun w ↦ ENNReal.ofReal (c (K.showAt B w))) =
      (hidden K.width K.candidate B).indicator (fun _ ↦ ENNReal.ofReal (log 2)) := by
    funext w
    have iff : K.showAt B w ∈ markedView B ↔ w ∈ hidden K.width K.candidate B := Iff.rfl
    by_cases h : w ∈ hidden K.width K.candidate B <;> simp [c,indicator,iff,h]
  rw [ht,lintegral_indicator_const (hidden_event K.local_test.measurable hB)]

theorem information {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {g : (ℕ → A) → Z} (hg : Measurable g)
    (he : K.equal_mass p) (hB : MeasurableSet B) :
    excess (iid p) (K.showAt B) (fun w ↦ w 0) g ≤
      ENNReal.ofReal (log 2) * iid p (hidden K.width K.candidate B) := by
  letI : Nonempty A := ⟨K.u 0⟩
  have hh := K.budget he hB
  rw [entropy_refine (K.show_map hB) hg (measurable_pi_apply 0),
     swap_cost (K.show_map hB) hg (measurable_pi_apply 0)] at hh
  exact le_trans le_self_add hh

end Kit

end FlagRecovery.Erasure
end
