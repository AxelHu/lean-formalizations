import AdaptiveReading
import ProductRates
import StoppedPredictions

/-! ### StopWords -/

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

variable [Monoid B] [MeasurableMul₂ B] {L : A → B} {S : Set B}

def products (hL : Measurable L) (hS : MeasurableSet S) : Plan A B where
  live := S
  go u := u.1 * L u.2
  test := hS
  step := measurable_fst.mul (hL.comp measurable_snd)

def word (T : Ω → Ω) (a : Ω → A) (L : A → B) (n : ℕ) (w : Ω) :=
  position L (takeWord n (tape T a w))

omit [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω] [MeasurableMul₂ B] in
lemma step (T : Ω → Ω) (a : Ω → A) (L : A → B) (i : ℕ) (w : Ω) :
    word T a L (i+1) w = L (a w) * word T a L i (T w) := by
  unfold word
  rw [position_step]
  congr 2

omit [MeasurableSpace Ω] in
lemma count_le (T : Ω → Ω) (a : Ω → A) (hL : Measurable L) (hS : MeasurableSet S)
    (n : ℕ) (b : B) (w : Ω) :
    ((products hL hS).steps T a n b w : ℝ≥0∞) ≤
      ∑ i ∈ Finset.range n, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b * word T a L i w) := by
  induction n generalizing b w with
  | zero => simp [Plan.steps]
  | succ n ih =>
    rw [Plan.steps]
    split
    · next hb =>
        change b ∈ S at hb
        have h0 : word T a L 0 w = 1 := by simp [word,position]
        rw [Nat.cast_add,Nat.cast_one,Finset.sum_range_succ',h0,mul_one,indicator_of_mem hb]
        refine add_le_add ((ih _ _).trans ?_) le_rfl
        apply Finset.sum_le_sum
        intro i _
        rw [step,← mul_assoc]
        exact le_rfl
    simp

lemma work_le (μ : Measure Ω) (hT : Measurable T) (ha : Measurable a)
    (hL : Measurable L) (hS : MeasurableSet S) (n : ℕ) :
    (products hL hS).work μ T a n 1 ≤
      ∑ i ∈ Finset.range n, μ ((word T a L i) ⁻¹' S) := by
  let F := fun i ↦ (word T a L i ⁻¹' S).indicator (1 : Ω → ℝ≥0∞)
  have hm (i) : Measurable (word T a L i) :=
    (measurable_position hL i).comp ((measurable_takeWord i).comp (measurable_tape hT ha))
  have hf (i) : Measurable (F i) := measurable_one.indicator (hm i hS)
  refine le_trans (b := ∫⁻ w, ∑ i ∈ Finset.range n, F i w ∂μ) (lintegral_mono fun w ↦ ?_) ?_
  · have hu := count_le T a hL hS n 1 w
    simp only [one_mul] at hu
    exact hu
  rw [lintegral_finset_sum _ (fun i _ ↦ hf i)]
  exact Finset.sum_le_sum fun i _ ↦ (lintegral_indicator_one (hm i hS)).le

end FlagRecovery.Stopped
end

/-! ### StopMatches -/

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

variable [Monoid B] [MeasurableMul₂ B] {L : A → B} {S : Set B}
variable {Z : Type*} [MulAction B Z] {g : Ω → Z} {K : Set Z}

omit [IsProbabilityMeasure μ] in
lemma state_carries (hT : Measurable T) (hμ : μ.map T = μ) (hL : Measurable L) (hS : MeasurableSet S)
    (he : ∀ᵐ w ∂μ, g w = L (a w) • g (T w)) (hk : ∀ᵐ w ∂μ, g w ∈ K) (n : ℕ) :
    ∀ᵐ w ∂μ, ∀ b : B, ∃ z ∈ K, (products hL hS).state T a n b w • z = b • g w := by
  induction n with
  | zero =>
    filter_upwards [hk] with w hw
    exact fun b ↦ ⟨g w,hw,rfl⟩
  | succ n ih =>
    have hi := ih
    rw [← hμ] at hi
    filter_upwards [hk,he,ae_of_ae_map hT.aemeasurable hi] with w hw hu hv
    intro b
    rw [Plan.state]
    split
    · obtain ⟨z,hz,ha⟩ := hv (b * L (a w))
      exact ⟨z,hz,ha.trans (by rw [mul_smul, ← hu])⟩
    exact ⟨g w,hw,rfl⟩

end FlagRecovery.Stopped
end

/-! ### StopScreen -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Stopped

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost FlagRecovery.Polygon

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [StandardBorelSpace Z] [Nonempty Z]

variable {T : Ω → Ω} {p : Measure A} [IsProbabilityMeasure p]


variable [Monoid B] [MeasurableMul₂ B] [MulAction B Z] [MeasurableSMul₂ B Z]
    {K : Set Z} {L : A → B}

lemma screen (D : Record μ v T a)
    (hi : (μ.map fun w ↦ (a w,T w)) = p.prod μ)
    (hg : Measurable g) (hL : Measurable L)
    (he : ∀ᵐ w ∂μ, g w = L (a w) • g (T w)) (hd : excess μ v a g ≠ ∞)
    (hK : MeasurableSet {u : B × Z | ∃ x ∈ K, u.1 • x = u.2}) (hk : ∀ᵐ w ∂μ, g w ∈ K)
    {E : Set (Y × (Z × Z))} (hE : MeasurableSet E)
    {S : Set B} (hs : MeasurableSet S)
    (hc : ∀ b ∉ S, ∀ y, ∀ x ∈ K, ∀ u ∈ K, (y,b • x,b • u) ∈ E)
    {R : ℝ≥0∞} (hR : R ≠ ∞)
    (hw : ∀ n : ℕ, ∑ i ∈ Finset.range n, μ ((word T a L i) ⁻¹' S) ≤ R)
    (k : ℕ) (hk' : 0 < k) :
    log k + tariff k / k ≤ (excess μ v a g).toReal * R.toReal + tariff k *
      (dispersion μ v g (event E)).toReal := by
  let P := products hL hs
  let G := {w : (Y × B) × Z | w.1.2 ∉ S ∧ ∃ x ∈ K, w.1.2 • x = w.2}
  have hG : MeasurableSet G :=
    (measurable_fst.snd hs.compl).inter ((measurable_fst.snd.prodMk measurable_snd) hK)
  have htail (n) : ∀ᵐ w ∂μ, P.state T a n 1 w ∉ P.live →
      ((v w,P.state T a n 1 w),g w) ∈ G := by
    filter_upwards [state_carries D.shift D.stationary hL hs he hk n] with w h
    obtain ⟨z,hz,hu⟩ := h 1
    rw [one_smul] at hu
    exact fun hx ↦ ⟨hx,z,hz,hu⟩
  have ho : Measurable (fun u : (Y × A) × Z ↦ L u.1.2 • u.2) :=
    (hL.comp measurable_fst.snd).smul measurable_snd
  refine P.agreement D hi hg ho (he.mono fun _ h ↦ h.symm) hd hR
    (fun n ↦ (work_le μ D.shift D.letter hL hs n).trans (hw n)) hE hG ?_ htail k hk'
  rintro y u z z' ⟨hl,x,hx,h⟩ ⟨_,x',hx',h'⟩
  change u • x = z at h
  change u • x' = z' at h'
  rw [← h,← h']
  exact hc u hl y x hx x' hx'

end FlagRecovery.Stopped
end
