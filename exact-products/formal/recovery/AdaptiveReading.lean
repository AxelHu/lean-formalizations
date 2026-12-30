import PosteriorUpdates
import BranchInformation

/-! ### StopPlan -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory


open FlagRecovery.Decoder

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → A}
    {T : Ω → Ω} {p : Measure A} [IsProbabilityMeasure p]

/-- Only the current state and the next letter enter the decision.
In particular the state may be the entire prefix. -/
structure Plan (A B : Type*) [MeasurableSpace A] [MeasurableSpace B] where
  live : Set B
  go : B × A → B
  test : MeasurableSet live
  step : Measurable go

namespace Plan

open scoped Classical

variable (D : Plan A B)

def state (T : Ω → Ω) (a : Ω → A) : ℕ → B → Ω → B
| 0, b, _ => b
| n+1, b, w => if b ∈ D.live then state T a n (D.go (b,a w)) (T w) else b

def steps (T : Ω → Ω) (a : Ω → A) : ℕ → B → Ω → ℕ
| 0, _, _ => 0
| n+1, b, w => if b ∈ D.live then steps T a n (D.go (b,a w)) (T w) + 1 else 0

omit [MeasurableSpace Ω] in
lemma cost_le (T : Ω → Ω) (a : Ω → A) (n : ℕ) (b : B) (w : Ω) :
    D.steps T a n b w ≤ n := by
  induction n generalizing b w with
  | zero => rfl
  | succ n ih =>
    rw [steps]
    split
    · exact Nat.succ_le_succ (ih _ _)
    · exact Nat.zero_le _

omit [MeasurableSpace Ω] in
lemma active (T : Ω → Ω) (a : Ω → A) (n : ℕ) (b : B) (w : Ω)
    (h : D.state T a n b w ∈ D.live) : D.steps T a n b w = n := by
  induction n generalizing b w with
  | zero => rfl
  | succ n ih =>
    rw [state] at h
    rw [steps]
    split at h <;> rename_i hb
    · rw [if_pos hb,ih _ _ h]
    · exact (hb h).elim

lemma state_map (hT : Measurable T) (ha : Measurable a) (n : ℕ) :
    Measurable (fun x : B × Ω ↦ D.state T a n x.1 x.2) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    simp only [state]
    exact Measurable.ite (measurable_fst D.test)
      (ih.comp ((D.step.comp (measurable_fst.prodMk (ha.comp measurable_snd))).prodMk
        (hT.comp measurable_snd))) measurable_fst

lemma steps_map (hT : Measurable T) (ha : Measurable a) (n : ℕ) :
    Measurable (fun x : B × Ω ↦ D.steps T a n x.1 x.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [steps]
    exact Measurable.ite (measurable_fst D.test)
      ((ih.comp ((D.step.comp (measurable_fst.prodMk (ha.comp measurable_snd))).prodMk
        (hT.comp measurable_snd))).add_const 1) measurable_const

end Plan

end FlagRecovery.Stopped
end

/-! ### StopWork -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory


open FlagRecovery.Decoder

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → A}
    {T : Ω → Ω} {p : Measure A} [IsProbabilityMeasure p]

namespace Plan

variable (D : Plan A B)


def work (μ : Measure Ω) (T : Ω → Ω) (a : Ω → A) (n : ℕ) (b : B) : ℝ≥0∞ :=
  ∫⁻ w, (D.steps T a n b w : ℝ≥0∞) ∂μ

lemma finite (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω) (a : Ω → A)
    (n : ℕ) (b : B) : D.work μ T a n b ≠ ∞ := by
  have h : D.work μ T a n b ≤ n :=
    lintegral_le_const (ae_of_all _ fun w ↦ Nat.cast_le.mpr (D.cost_le T a n b w))
  exact ne_top_of_le_ne_top (by finiteness) h

lemma cost_map (μ : Measure Ω) [IsProbabilityMeasure μ] (hT : Measurable T)
    (ha : Measurable a) (n : ℕ) : Measurable (D.work μ T a n) :=
  Measurable.lintegral_prod_right
    (measurable_of_countable (fun i : ℕ ↦ (i : ℝ≥0∞)) |>.comp (D.steps_map hT ha n))

omit [IsProbabilityMeasure p] in
lemma work_next (hT : Measurable T) (ha : Measurable a)
    (hi : (μ.map fun w ↦ (a w,T w)) = p.prod μ) {b : B} (hb : b ∈ D.live) (n : ℕ) :
    D.work μ T a (n+1) b = 1 + ∫⁻ x, D.work μ T a n (D.go (b,x)) ∂p := by
  let F := fun u : A × Ω ↦ (D.steps T a n (D.go (b,u.1)) u.2 : ℝ≥0∞)
  have hf : Measurable F := (measurable_of_countable _).comp
    ((D.steps_map hT ha n).comp ((D.step.comp
      (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
  have h : D.work μ T a (n+1) b =
      ∫⁻ w, F (a w,T w) + 1 ∂μ := by
    unfold work
    exact lintegral_congr fun _ ↦ by simp [F,steps,hb]
  rw [h,lintegral_add_right _ measurable_const,← lintegral_map hf (ha.prodMk hT),hi,
    lintegral_prod _ hf.aemeasurable,lintegral_const,measure_univ,mul_one,add_comm]
  rfl

end Plan

end FlagRecovery.Stopped
end

/-! ### StopInformation -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost FlagRecovery.PositionTail

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Z] [Nonempty Z]

variable {T : Ω → Ω} {p : Measure A} [IsProbabilityMeasure p]

variable {H : (Y × A) × Z → Z}

namespace Plan

variable (D : Plan A B)


/-- The observation is the actual state after an adaptive number of
letters, capped at n. Its conditional cost is controlled by the mean
number of letters read. The underlying sample need not be a sequence. -/
theorem information (Y₀ : Record μ v T a)
    (hi : (μ.map fun w ↦ (a w,T w)) = p.prod μ)
    (hg : Measurable g) (hH : Measurable H)
    (he : ∀ᵐ w ∂μ, H ((v (T w),a w),g (T w)) = g w)
    (hd : excess μ v a g ≠ ∞) (n : ℕ) (b : B) :
    excess μ v (D.state T a n b) g ≤ excess μ v a g * D.work μ T a n b := by
  have hv := Y₀.observable
  have ht := Y₀.shift
  have ha := Y₀.letter
  induction n generalizing b with
  | zero =>
    rw [show D.state T a 0 b = fun _ ↦ b from rfl,fixed hv hg]
    exact bot_le
  | succ n ih =>
    by_cases hb : b ∈ D.live
    · let R := fun u : A × Ω ↦ D.state T a n (D.go (b,u.1)) u.2
      have hr : Measurable R := (D.state_map ht ha n).comp
        ((D.step.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
      let C := fun x ↦ excess μ v a g * D.work μ T a n (D.go (b,x))
      have hc (x) : C x ≠ ∞ := ENNReal.mul_ne_top hd (D.finite μ T a n _)
      have h₁ := branch Y₀ hi hg hH he hr hc (fun x ↦ ih (D.go (b,x)))
      have hm : Measurable (fun x ↦ D.work μ T a n (D.go (b,x))) :=
        (D.cost_map μ ht ha n).comp (D.step.comp measurable_prodMk_left)
      have h₂ : Measurable (fun w ↦ (a w,R (a w,T w))) := ha.prodMk (hr.comp (ha.prodMk ht))
      have h₃ : Measurable (D.state T a (n+1) b) := (D.state_map ht ha (n+1)).comp measurable_prodMk_left
      have h₄ := post_cost hv hg h₂ h₃ measurable_snd.snd
        (ae_of_all μ fun w ↦ show R (a w,T w) = D.state T a (n+1) b w from
          by rw [state,if_pos hb])
      rw [swap_cost hv h₂ hg] at h₁
      unfold C at h₁
      rw [lintegral_const_mul _ hm] at h₁
      rw [D.work_next ht ha hi hb n,mul_add,mul_one]
      exact (swap_cost hv h₃ hg).le.trans (h₄.trans h₁)
    rw [show D.state T a (n+1) b = fun _ ↦ b from by funext; rw [state,if_neg hb],fixed hv hg]
    exact bot_le

end Plan

end FlagRecovery.Stopped
end
