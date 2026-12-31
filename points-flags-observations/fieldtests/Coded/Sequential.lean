import Coded.Forecast

/-! # Charging the prefix one position at a time -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

section Charge

namespace Probe

variable {A : Type*} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [StandardBorelSpace A] [Nonempty A] {M Y D : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {m : (ℕ → A) → M} {c : (ℕ → A) → D} {n : ℕ}

def guess (c : (ℕ → A) → D) (n : ℕ) (f : (Fin n → A) × D → Y) (w : ℕ → A) :=
  f (takeWord n w,c w)

omit [Nonempty A] [StandardBorelSpace A] [Nonempty D] [StandardBorelSpace D]
    [Nonempty Y] [StandardBorelSpace Y] in
lemma measurable_guess (hc : Measurable c) {f : (Fin n → A) × D → Y} (hf : Measurable f) :
    Measurable (guess c n f) := hf.comp ((measurable_takeWord _).prodMk hc)

def residual (p : Measure A) [IsProbabilityMeasure p]
    (m : (ℕ → A) → M) (c : (ℕ → A) → D) (n : ℕ) :=
  entropy (iid p) (fun w => (m w,takeWord n w)) c

/-- Sequential prediction spends only conditional information in the report.
The report itself need not be a function of a finite prefix. -/
theorem charge (hm : Measurable m) (hc : Measurable c)
    {f : (Fin n → A) × D → Y} (hf : Measurable f) :
    info (iid p) (first ∘ tailSeq n) (guess c n f) + residual p m c (n+1) ≤
      residual p m c n := by
  have ha := (measurable_first (A := A)).comp (measurable_tailSeq n)
  have hw := measurable_takeWord (A := A) n
  have hg := measurable_guess hc hf
  have h : AtCut p (fun _ => n) (fun w => (m w,takeWord n w)) := by
    apply fixed_report (hm.prodMk hw) (f := fun a => (Classical.arbitrary M,a))
      (measurable_const.prodMk measurable_id)
    exact ae_of_all _ fun _ => Prod.ext (Subsingleton.elim _ _) rfl
  have hz := free hm h measurable_first
  have ht := post_cost (μ := iid p) hm ha (hw.prodMk hc) hg (hf.comp measurable_snd)
    (ae_of_all _ fun _ => rfl)
  rw [chain_cost hm ha hw hc,swap_cost hm ha hw,hz,zero_add] at ht
  unfold residual
  rw [← trivial_base hm ha hg,entropy_refine (hm.prodMk hw) ha hc]
  refine add_le_add ht ?_
  let g := fun z : M × (Fin (n+1) → A) =>
    ((z.1,fun i : Fin n => z.2 i.castSucc),z.2 (Fin.last n))
  have hG : Measurable g := by unfold g; fun_prop
  apply decrease ((hm.prodMk hw).prodMk ha) hc (hm.prodMk (measurable_takeWord _)) hG
  apply ae_of_all
  intro w
  exact Prod.ext rfl (by simp [g,first,tailSeq,takeWord])

end Probe

end Charge

section Average

namespace Probe

variable {A : Type*} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [StandardBorelSpace A] [Nonempty A] {M Y D : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {m : (ℕ → A) → M} {c : (ℕ → A) → D} {n : ℕ}
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {y : (ℕ → A) → Y} {b δ : ℝ}

/-- No independence is required among the individual prediction errors. -/
theorem average (hm : Measurable m) (hy : Measurable y) (hb : 0 ≤ b)
    (hi : ENNReal.ofReal b < info (iid p) first y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : (ℕ → A) → D), Measurable c →
      ∀ f : ∀ i : ℕ, (Fin i → A) × D → Y, (∀ i, Measurable (f i)) →
        ∀ n : ℕ, n • ENNReal.ofReal b ≤ entropy (iid p) m c +
          ENNReal.ofReal (b/δ * ∑ i ∈ Finset.range n, miss p y δ i (guess c i (f i))) := by
  obtain ⟨δ,hδ,h⟩ := uniform hb hy hi
  refine ⟨δ,hδ,?_⟩
  intro c hc f hf
  let e (i : ℕ) := miss p y δ i (guess c i (f i))
  have he (i) : 0 ≤ e i := measureReal_nonneg
  have h0 := div_nonneg hb hδ.le
  have one (i : ℕ) : ENNReal.ofReal b + residual p m c (i+1) ≤
      residual p m c i + ENNReal.ofReal (b/δ * e i) := by
    have step := charge (p := p) hm hc (hf i)
    rcases le_or_gt (e i) δ with he'|he'
    · exact (add_le_add_left (h i _ (measurable_guess hc (hf i)) he').le _).trans
        (step.trans le_self_add)
    rw [add_comm]
    have h1 : b ≤ b/δ * e i :=
      (div_mul_cancel₀ b hδ.ne').symm.trans_le (mul_le_mul_of_nonneg_left he'.le h0)
    exact add_le_add (le_add_self.trans step) (ENNReal.ofReal_le_ofReal h1)
  intro n
  suffices n • ENNReal.ofReal b + residual p m c n ≤ entropy (iid p) m c +
      ENNReal.ofReal (b/δ * ∑ i ∈ Finset.range n, e i) from le_self_add.trans this
  induction n with
  | zero =>
    simp only [zero_smul,zero_add,Finset.range_zero,Finset.sum_empty,mul_zero,
      ENNReal.ofReal_zero,add_zero]
    exact decrease hm hc (hm.prodMk (measurable_takeWord 0)) measurable_fst (ae_of_all _ fun _ => rfl)
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ENNReal.ofReal_add
      (mul_nonneg h0 (Finset.sum_nonneg fun i _ => he i)) (mul_nonneg h0 (he n)),succ_nsmul,
      add_assoc,← add_assoc (entropy _ _ _)]
    exact (add_le_add_right (one n) _).trans (by
      rw [← add_assoc]
      exact add_le_add_left ih _)

end Probe

end Average

section Accuracy

namespace Probe

variable {A : Type*} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [StandardBorelSpace A] [Nonempty A] {M Y D : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {m : (ℕ → A) → M} {c : (ℕ → A) → D} {n : ℕ}
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {y : (ℕ → A) → Y} {b δ : ℝ}

/-- A single error test, averaged over the n positions.
A different forecast rule can be used at each time. -/
def Predicts (p : Measure A) [IsProbabilityMeasure p] (y : (ℕ → A) → Y)
    (c : (ℕ → A) → D) (n : ℕ) (δ : ℝ) : Prop :=
  ∃ f : ∀ i : ℕ, (Fin i → A) × D → Y, (∀ i, Measurable (f i)) ∧
    ∑ i ∈ Finset.range n, miss p y δ i (guess c i (f i)) ≤ n * δ

theorem accuracy (hm : Measurable m) (hy : Measurable y)
    {s ε : ℝ} (hε : 0 < ε) (hi : ENNReal.ofReal s ≤ info (iid p) first y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : (ℕ → A) → D), Measurable c → ∀ n : ℕ, Predicts p y c n δ →
      n • ENNReal.ofReal s ≤ entropy (iid p) m c + n • ENNReal.ofReal ε := by
  rcases le_or_gt s ε with h|h
  · exact ⟨1,one_pos,fun c _ n _ =>
      (nsmul_le_nsmul_right (ENNReal.ofReal_le_ofReal h) n).trans le_add_self⟩
  let b := s - ε/2
  have hb : 0 < b := by unfold b; linarith
  have hbs := ((ENNReal.ofReal_lt_ofReal_iff (hε.trans h)).mpr
    (show b < s by unfold b; linarith)).trans_le hi
  obtain ⟨t,ht,h⟩ := average (D := D) hm hy hb.le hbs
  let d := min t (ε/2 / (b/t))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro c hc n hp
  obtain ⟨f,hf,he⟩ := hp
  have ht' : ∑ i ∈ Finset.range n, miss p y t i (guess c i (f i)) ≤ n * d := by
    refine le_trans (Finset.sum_le_sum ?_) he
    intro i _
    exact measureReal_mono (fun _ hw => (show d ≤ t from min_le_left _ _).trans hw)
  have ht'' : b/t * d ≤ ε/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (div_pos hb ht)).mp (min_le_right _ _)
  have h0 := mul_le_mul_of_nonneg_left ht' (div_pos hb ht).le
  rw [mul_left_comm] at h0
  have h1 := h0.trans (mul_le_mul_of_nonneg_left ht'' (Nat.cast_nonneg n))
  have h2 := (h c hc f hf n).trans (add_le_add_right (ENNReal.ofReal_le_ofReal h1) _)
  rw [← nsmul_eq_mul,ENNReal.ofReal_nsmul] at h2
  have ha : ENNReal.ofReal s = ENNReal.ofReal b + ENNReal.ofReal (ε/2) := by
    rw [← ENNReal.ofReal_add hb.le (half_pos hε).le]
    simp [b]
  rw [ha,nsmul_add]
  apply (add_le_add_left h2 _).trans
  rw [add_assoc,← nsmul_add,← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]

end Probe

end Accuracy

section Seed

namespace Probe

variable {A : Type*} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [StandardBorelSpace A] [Nonempty A] {M Y D : Type*}
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {m : (ℕ → A) → M} {c : (ℕ → A) → D} {n : ℕ}
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {y : (ℕ → A) → Y} {b δ : ℝ}

variable {R : Type*} [MeasurableSpace R] {ν : Measure R} [IsProbabilityMeasure ν]

omit [StandardBorelSpace A] [Nonempty A] in
lemma seed {V : Set (R × (ℕ → A))} (hV : MeasurableSet V) :
    ∃ x : R, (iid p).real (Prod.mk x ⁻¹' V) ≤ (ν.prod (iid p)).real V := by
  obtain ⟨x,hx⟩ := exists_le_lintegral (μ := ν)
    (measurable_measure_prodMk_left (ν := iid p) hV).aemeasurable
  rw [← Measure.prod_apply hV] at hx
  exact ⟨x,ENNReal.toReal_mono (measure_ne_top _ _) hx⟩

def randomMiss (p : Measure A) [IsProbabilityMeasure p] (y : (ℕ → A) → Y)
    (c : (ℕ → A) → D) (δ : ℝ) (ν : Measure R)
    (i : ℕ) (f : R × (Fin i → A) × D → Y) :=
  (ν.prod (iid p)).real {z | δ ≤ dist (f (z.1,takeWord i z.2,c z.2)) (y (tailSeq i z.2))}

omit [Nonempty A] [StandardBorelSpace A] [Nonempty D] [StandardBorelSpace D]
    [Nonempty Y] [StandardBorelSpace Y] in
theorem Predicts.random (hc : Measurable c) (hy : Measurable y)
    {f : ∀ i : ℕ, R × (Fin i → A) × D → Y} (hf : ∀ i, Measurable (f i))
    (h : ∑ i ∈ Finset.range n, randomMiss p y c δ ν i (f i) ≤ n * δ) :
    Predicts p y c n δ := by
  have ht (i : ℕ) : ∃ x, miss p y δ i (guess c i (fun z => f i (x,z))) ≤
      randomMiss p y c δ ν i (f i) :=
    seed (V := {z | δ ≤ dist (f i (z.1,takeWord i z.2,c z.2)) (y (tailSeq i z.2))})
      (measurableSet_le measurable_const (((hf i).comp (measurable_fst.prodMk
        (((measurable_takeWord i).comp measurable_snd).prodMk (hc.comp measurable_snd)))).dist
        (hy.comp ((measurable_tailSeq i).comp measurable_snd))))
  choose x hx using ht
  exact ⟨fun i z => f i (x i,z),fun i => (hf i).comp measurable_prodMk_left,
    (Finset.sum_le_sum fun i _ => hx i).trans h⟩

end Probe

end Seed

end LocalTest.Masked
end
