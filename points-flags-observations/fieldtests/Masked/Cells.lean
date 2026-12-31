import Masked.Divergence
import DivergenceProbes

/-! # Applying a finite local test on a random finite support -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked

section Atom

/- Two inherited lemmas. These are ErasurePrices.atom_upper and
Tail.Cost.atom_kl with the loss abbreviation expanded. Only their
existing divergence and binary-test dependencies are needed here. -/
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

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

lemma atom_kl {ν : Measure Z} [IsProbabilityMeasure ν] {z : Z} (h : 0 < ν {z}) :
    klDiv (Measure.dirac z) ν = ENNReal.ofReal (-log (ν.real {z})) := by
  have hp : 0 < ν.real {z} := ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  have u : klDiv (Measure.dirac z) ν ≤ ENNReal.ofReal (-log (ν.real {z})) := by
    apply atom_upper
    rw [neg_neg,Real.exp_log hp,measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply le_antisymm u
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top u
  apply (ENNReal.ofReal_le_iff_le_toReal fin).2
  have a := binary_test fin (measurableSet_singleton z)
  simpa [show (Measure.dirac z).real {z} = 1 by simp [measureReal_def],one_div,Real.log_inv] using a

end Atom

section Points

structure Points {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : Finset X) : Prop where
  full : ∀ᵐ x ∂μ, x ∈ F
  pos : ∀ x ∈ F, 0 < μ {x}

namespace Points

open scoped Classical
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : Finset X} (q : Points μ F)

include q

omit [IsProbabilityMeasure μ] in
theorem mass (f : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) = ∑ x ∈ F, f x * μ {x} := by
  have e : μ.restrict (↑F : Set X) = μ := Measure.restrict_eq_self_of_ae_mem q.full
  have u := lintegral_finset (μ := μ) F f
  exact Eq.trans (congrArg (fun ν : Measure X => ∫⁻ x, f x ∂ν) e.symm) u

theorem norm : ∑ x ∈ F, μ.real {x} = 1 := by
  have h := q.mass (fun _ => 1)
  simp only [lintegral_const,measure_univ,one_mul] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_one,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at he
  exact he.symm

omit [StandardBorelSpace X] in
theorem positive {x : X} (hx : x ∈ F) : 0 < μ.real {x} :=
  ENNReal.toReal_pos (q.pos x hx).ne' (measure_ne_top _ _)

omit q [StandardBorelSpace X] in
theorem surprise (x : X) : 0 ≤ -log (μ.real {x}) := by
  have he : μ.real {x} ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (μ := μ) (Set.subset_univ ({x} : Set X)))
  exact neg_nonneg.mpr (log_nonpos measureReal_nonneg he)

variable [MeasurableSpace Y] (V : X → Measure Y) [∀ x, IsProbabilityMeasure (V x)]

def channel (q : Points μ F) : Channel X Y where
  weight x := if x ∈ F then (μ {x}).toNNReal else 1
  pos x := by
    split
    · exact ENNReal.toNNReal_pos (q.pos _ (by assumption)).ne' (measure_ne_top _ _)
    exact zero_lt_one
  row := V
  prob := fun x => inferInstance

omit [StandardBorelSpace X] in
theorem weight {x : X} (hx : x ∈ F) : ((channel V q).weight x:ℝ) = μ.real {x} := by
  simp only [channel,if_pos hx,ENNReal.coe_toNNReal_eq_toReal,measureReal_def]

theorem normalized : (channel V q).normalized F := by
  exact (Finset.sum_congr rfl fun _ hx => weight q V hx).trans q.norm

end Points

end Points

section Fibre

namespace Points

variable {C X Y : Type*} [MeasurableSpace C] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] (K : Kernel C X) [IsMarkovKernel K]
    (U : Kernel (C × X) Y) [IsMarkovKernel U]
    {c : C} {F : Finset X} (q : Points (K c) F)

abbrev actual (q : Points (K c) F) := channel (fun x => U (c,x)) q

theorem match_mix (q : Points (K c) F) :
    (actual K U q).mix F = mixture K U c := by
  ext s hs
  rw [Channel.mix, Measure.finset_sum_apply,mixture_apply K U c hs,q.mass]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_comm]
  have he : ((actual K U q).weight x : ℝ≥0∞) = K c {x} := by
    simp only [actual, channel, if_pos hx, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  rw [he]
  rfl

theorem read_info (q : Points (K c) F) :
    cost K U (mixture K U) c =
      ENNReal.ofReal (log 2 * (actual K U q).information F) := by
  let A := actual K U q
  rw [Channel.information,mul_div_cancel₀ _ log_two_pos.ne',ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => mul_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg),cost,q.mass]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _),ENNReal.ofReal_toReal (A.finite_kl hx),
    ← match_mix K U q, mul_comm]
  have he : ((actual K U q).weight x:ℝ) = (K c).real {x} := q.weight _ hx
  rw [he, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

theorem read_entropy (q : Points (K c) F) :
    cost K (Kernel.deterministic Prod.snd measurable_snd) K c =
      ENNReal.ofReal (log 2 * (actual K U q).entropy F) := by
  have nn (x) (hx : x ∈ F) : 0 ≤ (↑((actual K U q).weight x) : ℝ) *
      (-log ((actual K U q).weight x)) := by
    rw [show ((actual K U q).weight x:ℝ) = (K c).real {x} from q.weight _ hx]
    exact mul_nonneg measureReal_nonneg (surprise _)
  rw [Channel.entropy,mul_div_cancel₀ _ log_two_pos.ne',
    ENNReal.ofReal_sum_of_nonneg nn,cost,q.mass]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Kernel.deterministic_apply, atom_kl (q.pos x hx),
    show ((actual K U q).weight x:ℝ) = (K c).real {x} from q.weight _ hx,
    ENNReal.ofReal_mul measureReal_nonneg,mul_comm]
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Points

end Fibre

section Cell

variable {C X Y : Type*} [MeasurableSpace C] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] (K : Kernel C X) [IsMarkovKernel K]
    (U : Kernel (C × X) Y) [IsMarkovKernel U]
    (u : Parameters) {L : ℕ} {c : C} {B : ℝ≥0∞}

/-- The choice of chart in each fibre need not be measurable.
All tests see the single transition law U. B bounds the expected
number of occupied shells in this one fibre. -/
def admissible (L : ℕ) (c : C) (B : ℝ≥0∞) : Prop :=
  ∃ (M : Frame X) (q : Points (K c) M.base),
    M.Doubling u.D ∧ (Points.actual K U q).Local M u L ∧
    ENNReal.ofReal ((Points.actual K U q).shells M) ≤ B

omit [StandardBorelSpace X] [MeasurableSpace X] in
theorem natural (A : Channel X Y) (M : Frame X) (hn : A.normalized M.base)
    (hd : M.Doubling u.D) (hb : u.b ≤ 1) (ht : A.Local M u L) (hl : u.threshold ≤ L) :
    log 2 * A.entropy M.base ≤ u.constant *
      (log 2 * A.information M.base + exp (-(L:ℝ)) * A.shells M) := by
  have lp : (0:ℝ) < L := by exact_mod_cast u.threshold_pos.trans_le hl
  have he := A.exponential M u hn hd hb ht hl le_rfl
  rw [div_self lp.ne',one_mul] at he
  have he' := mul_le_mul_of_nonneg_left he log_two_pos.le
  have h1 := mul_le_of_le_one_left
    (mul_nonneg (exp_pos (-(L:ℝ))).le (A.shells_nn M)) log_two_le_one
  linarith only [he', mul_le_mul_of_nonneg_left h1 (zero_le_one.trans u.constant_le)]

theorem cell (hb : u.b ≤ 1) (hl : u.threshold ≤ L) (h : admissible K U u L c B) :
    cost K (Kernel.deterministic Prod.snd measurable_snd) K c ≤
      ENNReal.ofReal u.constant * (cost K U (mixture K U) c +
        ENNReal.ofReal (exp (-(L:ℝ))) * B) := by
  obtain ⟨M,q,hd,ht,hs⟩ := h
  let A := Points.actual K U q
  have he := natural u A M (q.normalized _) hd hb ht hl
  rw [Points.read_entropy K U q, Points.read_info K U q]
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_mul (zero_le_one.trans u.constant_le),
    ENNReal.ofReal_add (mul_nonneg log_two_pos.le (A.information_nn _))
      (mul_nonneg (exp_pos _).le (A.shells_nn M)),
    ENNReal.ofReal_mul (exp_pos _).le]
  exact mul_le_mul_right (add_le_add_right (mul_le_mul_right hs _) _) _

end Cell

section Average

variable {Ω C X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [Nonempty Y] {r : Measure Ω} [IsProbabilityMeasure r]
    {c : Ω → C} {a : Ω → X} {v : Ω → Y}


variable (u : Parameters) {L : ℕ} {B : C → ℝ≥0∞}

/-- A single joint law for the report, the finite conditional label
and the observation. Neither the report nor the observation needs
to be discrete. No measurable choice of trees or charts is required. -/
theorem conditional_bound (hc : Measurable c) (ha : Measurable a) (hv : Measurable v)
    (U : Kernel (C × X) Y) [IsMarkovKernel U]
    (hjoint : r.map (fun z => ((c z,a z),v z)) = r.map (fun z => (c z,a z)) ⊗ₘ U)
    (hb : u.b ≤ 1) (hl : u.threshold ≤ L)
    (tests : ∀ᵐ b ∂r.map c, admissible (posterior r c a) U u L b (B b)) :
    entropy r c a ≤ ENNReal.ofReal u.constant *
      (excess r c a v + ENNReal.ofReal (exp (-(L:ℝ))) * ∫⁻ b, B b ∂r.map c) := by
  let K := posterior r c a
  rw [self_cost hc ha,read_cost hc ha hv U hjoint,
    ← lintegral_const_mul' (ENNReal.ofReal (exp (-(L:ℝ)))) _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (measurable_cost K U (mixture K U)),
    ← lintegral_const_mul' (ENNReal.ofReal u.constant) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [tests] with b he using cell K U u hb hl he

theorem observed (hc : Measurable c) (ha : Measurable a) (hv : Measurable v)
    (hb : u.b ≤ 1) (hl : u.threshold ≤ L)
    (tests : ∀ᵐ b ∂r.map c, admissible (posterior r c a)
      (posterior r (fun z => (c z,a z)) v) u L b (B b)) :
    entropy r c a ≤ ENNReal.ofReal u.constant *
      (excess r c a v + ENNReal.ofReal (exp (-(L:ℝ))) * ∫⁻ b, B b ∂r.map c) :=
  conditional_bound u hc ha hv _ (joint_posterior hv) hb hl tests

end Average

end LocalTest.Masked
end
