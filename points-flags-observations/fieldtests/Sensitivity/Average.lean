import Sensitivity.Forecast

/-! # Charging each prediction against the same conditional entropy -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Sensitivity

section Others

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
theorem other_letters (p : Measure A) [IsProbabilityMeasure p]
    (ht : Measurable t) (i r : ℕ) :
    excess (iid p) (here t i) (first ∘ tailSeq i)
      (fun w => (takeWord i w,maskWord t r (tailSeq (i+1) w))) = 0 := by
  let C := fun _ : ℕ → A => ()
  let u := first ∘ tailSeq (A := A) i
  let B := fun w => ((t ∘ u) w,u w)
  let R := maskWord t r ∘ tailSeq (i+1)
  have hc : Measurable C := measurable_const
  have hu : Measurable u := measurable_first.comp (measurable_tailSeq _)
  have hb : Measurable B := (ht.comp hu).prodMk hu
  have hp := measurable_takeWord (A := A) i
  have hr : Measurable R := (measurable_maskWord ht _).comp (measurable_tailSeq _)
  have h₁ : excess (iid p) C (takeWord i) B = 0 := by
    have h : AtCut p (fun _ => i) (fun w => (C w,takeWord i w)) :=
      fixed_report (hc.prodMk hp) (measurable_const.prodMk measurable_id)
        (ae_of_all _ fun _ => rfl)
    exact free hc h ((ht.comp measurable_first).prodMk measurable_first)
  have h₂ : excess (iid p) C (fun w => (takeWord i w,B w)) R = 0 := by
    have h : AtCut p (fun _ => i+1) (fun w => (C w,takeWord i w,B w)) := by
      refine fixed_report (hc.prodMk (hp.prodMk hb)) (f := fun v =>
        ((),start i 1 v,t (v (Fin.last i)),v (Fin.last i))) ?_ ?_
      · exact measurable_const.prodMk ((measurable_pi_lambda _ fun _ =>
          measurable_pi_apply _).prodMk ((ht.comp (measurable_pi_apply _)).prodMk
            (measurable_pi_apply _)))
      exact ae_of_all _ fun w => by
        have he : takeWord (i+1) w (Fin.last i) = u w := by simp [u,takeWord,first,tailSeq]
        dsimp only
        rw [he]
        rfl
    exact free hc h (measurable_maskWord ht r)
  rw [swap_cost hc (hp.prodMk hb) hr,chain_cost hc hr hp hb,add_eq_zero] at h₂
  have h₃ : excess (iid p) C B (fun w => (takeWord i w,R w)) = 0 := by
    rw [chain_cost hc hb hp hr,swap_cost hc hb hp,h₁,zero_add,
      swap_cost (hc.prodMk hp) hb hr]
    exact h₂.2
  rw [swap_cost hc hb (hp.prodMk hr)] at h₃
  unfold B at h₃
  rw [chain_cost hc (hp.prodMk hr) (ht.comp hu) hu,add_eq_zero] at h₃
  exact (swap_cost (hc.prodMk (ht.comp hu)) hu (hp.prodMk hr)).trans h₃.2

end Others

section Current

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
variable {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {d : (ℕ → A) → D}
theorem current (p : Measure A) [IsProbabilityMeasure p] (ht : Measurable t)
    (hd : Measurable d) {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (i r : ℕ) {f : (Fin i → A) × D → Y} (hf : Measurable f) :
    excess (iid p) (here t i) (first ∘ tailSeq i) (Probe.guess d i f) +
      entropy (iid p) (ahead t (i+1+r) (i+1)) d ≤
        entropy (iid p) (ahead t (i+1+r) i) d := by
  let u := first ∘ tailSeq (A := A) i
  let z := fun w => (takeWord i w,maskWord t r (tailSeq (i+1) w))
  let B := fun w => (here t i w,z w)
  have hc := here_meas ht i
  have hu : Measurable u := measurable_first.comp (measurable_tailSeq _)
  have hz : Measurable z := (measurable_takeWord i).prodMk
    ((measurable_maskWord ht r).comp (measurable_tailSeq _))
  have hb : Measurable B := hc.prodMk hz
  have h₁ : excess (iid p) (here t i) u (Probe.guess d i f) ≤ excess (iid p) B u d := by
    have he := post_cost (μ := iid p) hc hu (hz.prodMk hd) (Probe.measurable_guess hd hf)
      (hf.comp (measurable_snd.fst.fst.prodMk measurable_snd.snd))
      (ae_of_all _ fun _ => rfl)
    have h₀ : excess (iid p) (here t i) u z = 0 := other_letters p ht i r
    rw [chain_cost hc hu hz hd,h₀,zero_add] at he
    exact he
  have h₂ : entropy (iid p) B d ≤ entropy (iid p) (ahead t (i+1+r) i) d := by
    refine decrease (ahead_meas ht _ _) hd hb (f := fun b =>
      (weld (i+1) r (weld i 1 (t ∘ b.2.1,fun _ => b.1.2),b.2.2),b.2.1)) ?_ ?_
    · exact ((weld_meas _ _).comp (((weld_meas _ _).comp
        (((packet_meas ht i).comp measurable_snd.fst).prodMk
          (measurable_pi_lambda _ fun _ => measurable_fst.snd))).prodMk
            measurable_snd.snd)).prodMk measurable_snd.fst
    apply ae_of_all
    intro w
    have ht' : (fun _ : Fin 1 => t (u w)) = block i 1 (t ∘ w) := by
      funext j
      have he : j.val = 0 := by omega
      simp only [block,takeWord,tailSeq,he,u,first,Function.comp_apply]
    change (weld (i+1) r (weld i 1 (takeWord i (t ∘ w),fun _ => t (u w)),
      block (i+1) r (t ∘ w)),takeWord i w) = _
    rw [ht',weld_read,weld_read]
    rfl
  apply le_trans _ h₂
  rw [entropy_refine hb hu hd]
  apply add_le_add h₁
  refine decrease (hb.prodMk hu) hd (ahead_meas ht _ _)
    (f := fun b => ((((),t (b.2 (Fin.last i))),
      (start i 1 b.2,finish (i+1) r b.1)),b.2 (Fin.last i))) ?_ ?_
  · exact ((measurable_const.prodMk (ht.comp ((measurable_pi_apply _).comp
      measurable_snd))).prodMk ((measurable_pi_lambda _ fun _ =>
        (measurable_pi_apply _).comp measurable_snd).prodMk
          (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp measurable_fst))).prodMk
            ((measurable_pi_apply _).comp measurable_snd)
  apply ae_of_all
  intro w
  have he : takeWord (i+1) w (Fin.last i) = u w := by simp [u,takeWord,first,tailSeq]
  dsimp only [ahead]
  rw [he]
  rfl

end Current

section Mean

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
variable {E : Set A} {x : A} {H : ℝ}
variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {y : (ℕ → A) → Y} {b : ℝ}
open Probe
variable {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
/-- Subtract the masks before charging the forecast. The mask must
erase a set of sufficiently large mass, uniformly in the word length. -/
theorem mean_cost (hy : Measurable y) (hb : 0 ≤ b)
    (hi : ENNReal.ofReal b < Probe.info (iid p) first y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Set A, E.Finite → p.real Eᶜ ≤ δ → ∀ (x : A)
      (c : (ℕ → A) → D), Measurable c →
      ∀ f : ∀ i : ℕ, (Fin i → A) × D → Y, (∀ i, Measurable (f i)) →
        ∀ n : ℕ, n • ENNReal.ofReal b ≤ entropy (iid p) (maskWord (blank E x) n) c +
          ENNReal.ofReal (b/δ * ∑ i ∈ Finset.range n, miss p y δ i (guess c i (f i))) := by
  obtain ⟨δ,hδ,h⟩ := uniform_mask hb hy hi
  refine ⟨δ,hδ,?_⟩
  intro E hE hsmall x c hc f hf n
  let t := blank E x
  have ht := measurable_blank hE x
  let d (i : ℕ) := entropy (iid p) (ahead t n i) c
  let e (i : ℕ) := miss p y δ i (guess c i (f i))
  have he (i) : 0 ≤ e i := measureReal_nonneg
  have h0 := div_nonneg hb hδ.le
  have one (i : ℕ) (hin : i < n) :
      ENNReal.ofReal b + d (i+1) ≤ d i + ENNReal.ofReal (b/δ * e i) := by
    have step := current p ht hc i (n-(i+1)) (hf i)
    rw [show i+1+(n-(i+1)) = n by omega] at step
    rcases le_or_gt (e i) δ with he'|he'
    · exact (add_le_add_left
        (h E hE hsmall x i _ (measurable_guess hc (hf i)) he').le _).trans
        (step.trans le_self_add)
    rw [add_comm]
    have h1 : b ≤ b/δ * e i :=
      (div_mul_cancel₀ b hδ.ne').symm.trans_le (mul_le_mul_of_nonneg_left he'.le h0)
    exact add_le_add (le_add_self.trans step) (ENNReal.ofReal_le_ofReal h1)
  suffices ∀ k ≤ n, k • ENNReal.ofReal b + d k ≤ entropy (iid p) (maskWord t n) c +
      ENNReal.ofReal (b/δ * ∑ i ∈ Finset.range k, e i) from le_self_add.trans (this n le_rfl)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [zero_smul,zero_add,Finset.range_zero,Finset.sum_empty,mul_zero,
      ENNReal.ofReal_zero,add_zero]
    exact decrease (measurable_maskWord ht n) hc (ahead_meas ht n 0)
      measurable_fst (ae_of_all _ fun _ => rfl)
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ,mul_add,ENNReal.ofReal_add
      (mul_nonneg h0 (Finset.sum_nonneg fun i _ => he i)) (mul_nonneg h0 (he k)),succ_nsmul,
      add_assoc,← add_assoc (entropy _ _ _)]
    exact (add_le_add_right (one k hk) _).trans (by
      rw [← add_assoc]
      exact add_le_add_left (ih (by omega)) _)

end Mean

section Accuracy

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
variable {E : Set A} {x : A} {H : ℝ}
variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {y : (ℕ → A) → Y} {b : ℝ}
open Probe
variable {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
theorem mask_accuracy (hy : Measurable y)
    {s ε : ℝ} (hε : 0 < ε) (hi : ENNReal.ofReal s ≤ Probe.info (iid p) first y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Set A, E.Finite → p.real Eᶜ ≤ δ → ∀ (x : A)
      (c : (ℕ → A) → D), Measurable c → ∀ n : ℕ, Predicts p y c n δ →
      n • ENNReal.ofReal s ≤ entropy (iid p) (maskWord (blank E x) n) c + n • ENNReal.ofReal ε := by
  rcases le_or_gt s ε with h|h
  · exact ⟨1,one_pos,fun _ _ _ _ c _ n _ =>
      (nsmul_le_nsmul_right (ENNReal.ofReal_le_ofReal h) n).trans le_add_self⟩
  let b := s - ε/2
  have hb : 0 < b := by unfold b; linarith
  have hbs := ((ENNReal.ofReal_lt_ofReal_iff (hε.trans h)).mpr
    (show b < s by unfold b; linarith)).trans_le hi
  obtain ⟨t,ht,h⟩ := mean_cost (D := D) hy hb.le hbs
  let d := min t (ε/2 / (b/t))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro E hE hp' x c hc n hp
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
  have h2 := (h E hE (hp'.trans (min_le_left _ _)) x c hc f hf n).trans (add_le_add_right (ENNReal.ofReal_le_ofReal h1) _)
  rw [← nsmul_eq_mul,ENNReal.ofReal_nsmul] at h2
  have ha : ENNReal.ofReal s = ENNReal.ofReal b + ENNReal.ofReal (ε/2) := by
    rw [← ENNReal.ofReal_add hb.le (half_pos hε).le]
    simp [b]
  rw [ha,nsmul_add]
  apply (add_le_add_left h2 _).trans
  rw [add_assoc,← nsmul_add,← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]

end Accuracy

end LocalTest.Masked.Sensitivity
end
