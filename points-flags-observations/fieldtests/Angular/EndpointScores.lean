import Angular.Passage

/-! # Full prefixes of near optimal tests with only a mean lower bound -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Angular
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe Readings
open scoped Matrix.Norms.Operator

section CommonClock

/-- A single family of long-time averages, with no information on the
rate of convergence or on averages over shorter moving windows. -/
theorem uniform_prefix {s : ℕ → ℝ} {a D δ : ℝ}
    (hs : Tendsto (fun t ↦ s t / t) atTop (𝓝 a))
    (hD : 0 ≤ D) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (t:ℝ) ≤ D*n → |s t - a*t| ≤ δ*n := by
  have h := Metric.tendsto_nhds.mp hs (δ/(D+1)) (by positivity)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  have hx : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Finset.range T, |s t - a*t| ≤ δ*n := by
    apply (Finset.eventually_all _).mpr
    intro t _
    exact (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (|s t - a*t| / δ))).mono fun n hn ↦
        (div_le_iff₀' hd).mp hn
  filter_upwards [hx] with n hn
  intro t ht
  rcases lt_or_ge t T with hlt|hle
  · exact hn t (Finset.mem_range.mpr hlt)
  obtain ⟨h₁,h₂⟩ := hT t hle
  have hp : (0:ℝ) < t := by positivity
  rw [Real.dist_eq,div_sub' hp.ne',mul_comm (t:ℝ) a,abs_div,Nat.abs_cast,
    div_lt_div_iff₀ hp (by positivity)] at h₁
  apply le_of_mul_le_mul_right _ (show 0 < D+1 by positivity)
  linarith only [h₁,mul_le_mul_of_nonneg_left ht hd.le,
    mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) n)]

end CommonClock

section Trimming

def clipped (s : ℕ → ℝ) (a w : ℝ) (t : ℕ) := s t - max 0 (a-w) * t

lemma clipped_advance {s : ℕ → ℝ} {a w : ℝ} {i j : ℕ} (h : i ≤ j) :
    clipped s a w j - clipped s a w i ≤ s j - s i := by
  unfold clipped
  linarith only [mul_le_mul_of_nonneg_left
    ((Nat.cast_le (α := ℝ)).mpr h) (le_max_left 0 (a-w))]

lemma clipped_end {H : ℝ} {s : ℕ → ℝ} {a w D δ : ℝ} {t n : ℕ}
    (ht : (t:ℝ) ≤ D*n)
    (hH : |H-w*t| ≤ δ*n)
    (hs : |s t-a*t| ≤ δ*n)
    (ha : w-δ ≤ a) (hp : 0 ≤ δ) :
    |H - clipped s a w t| ≤ ((2+D)*δ)*n := by
  have hD := mul_le_mul_of_nonneg_left ht hp
  have he : 0 ≤ δ*t := by positivity
  have h : 0 ≤ D*δ*n := by linarith only [hD,he]
  unfold clipped
  rw [abs_le] at hH hs ⊢
  rcases le_total 0 (a-w) with h'|h'
  · rw [max_eq_right h']
    constructor <;> linarith only [hH,hs,h]
  rw [max_eq_left h',zero_mul,sub_zero]
  have h₁ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) t)
  have h₂ := mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) t)
  constructor <;> linarith only [h₁,h₂,hH,hs,hD,h]

end Trimming

section ScoreFit

open Finset
variable {Ω V W : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace W]
    {b : ℕ → Measure Ω} {x : Ω} {K N : ℕ → ℕ} {J : ℕ → Run Ω V W}
    {d : ℕ} {β C : ℝ}

variable {w D : ℝ} {L : ℕ}

/-- No restrictions on the speed of convergence of the prefix averages.
The bounded horizon and whole-mesh estimate are needed at chain ends only. -/
def EndsAt (J : ℕ → Run Ω V W) (K : ℕ → ℕ) (b : ℕ → Measure Ω) (x : Ω)
    (w D : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ j : ℕ,
    (j < (J n).lag ∨ K n ≤ j ∧ j < K n + (J n).lag) →
    ((J n).time j : ℝ) ≤ D*n ∧
      |(J n).surprise b x j - w*(J n).time j| ≤ δ*n

def Rows (J : ℕ → Run Ω V W) (K : ℕ → ℕ) (b : ℕ → Measure Ω) (x : Ω)
    (β δ : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ j < K n,
    (J n).time j ≤ (J n).time (j+(J n).lag) ∧
    (J n).overhang b x j ≤ δ * block β n ∧
    s ((J n).time (j+(J n).lag)) - s ((J n).time j) - δ * block β n ≤
      (J n).advance b x j ∧
    (J n).predict b x j ≤ δ * block β n

theorem of_scores (hL : ∀ᶠ n in atTop, (J n).lag ≤ L)
    (hC : 0 ≤ C) (hk : ∀ᶠ n in atTop, (K n : ℝ) * block β n ≤ C*n)
    (hD : 0 ≤ D) (he : EndsAt J K b x w D)
    (hs : ∀ δ : ℝ, 0 < δ → ∃ (s : ℕ → ℝ) (a : ℝ), w-δ ≤ a ∧
      Tendsto (fun t ↦ s t / t) atTop (𝓝 a) ∧ Rows J K b x β δ s) :
    Fits J K b x := by
  apply of_tolerances hL hC hk
  intro ε hε
  let δ := ε/(2+D)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : (2+D)*δ = ε := mul_div_cancel₀ _ (by positivity)
  have hl : δ ≤ ε := by
    linarith only [hδ,hd,mul_nonneg hD hd.le]
  obtain ⟨s,a,ha,h₁,h₂⟩ := hs δ hd
  filter_upwards [he δ hd,uniform_prefix h₁ hD hd,h₂] with n hn hu hj
  let S := fun j ↦ clipped s a w ((J n).time j)
  have hb (j) (hg : j < (J n).lag ∨ K n ≤ j ∧ j < K n + (J n).lag) :
      |(J n).surprise b x j - S j| ≤ ε*n := by
    obtain ⟨ht,hH⟩ := hn j hg
    have h := clipped_end ht hH (hu _ ht) ha hd.le
    rw [hδ] at h
    exact h
  have hh := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) (block β n))
  refine ⟨S,fun j h ↦ (abs_le.mp (hb j (.inl h))).1,
    fun j h ↦ (abs_le.mp (hb (K n+j) (.inr ⟨Nat.le_add_right _ _,by omega⟩))).2,
    fun j h ↦ (hj j h).2.1.trans hh,?_,fun j h ↦ (hj j h).2.2.2.trans hh⟩
  intro j h
  exact (sub_le_sub (clipped_advance (hj j h).1) hh).trans (hj j h).2.2.1

end ScoreFit

end Angular
end
