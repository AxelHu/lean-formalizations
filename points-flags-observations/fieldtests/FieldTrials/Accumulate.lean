import FieldTrials.Prices

/-! # The signed shift bound and the sum of absolute changes -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FieldTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials
open FlagWindows

section Accumulate

variable {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J] {d k n j : ℕ}
    {K : ℕ → ℕ} {β : ℝ} {x : Ω} {p : ℕ → Measure Ω}
    {Z : ℕ → Run Ω (FlagTiles.Label d) (Value d k J)}

open Finset

def localGain (R : Sheet Ω d k J) (p : ℕ → Measure Ω) (x : Ω) :=
  movement (p R.start) (p R.stop) (physical R.report) (details R.report) x

def localSum (Z : ℕ → Run Ω (FlagTiles.Label d) (Value d k J)) (K : ℕ → ℕ)
    (p : ℕ → Measure Ω) (x : Ω) (n : ℕ) :=
  ∑ j ∈ range (K n), |localGain ((Z n).probe j) p x|

def signedGap (z : Run Ω (FlagTiles.Label d) (Value d k J)) (p : ℕ → Measure Ω)
    (x : Ω) (j : ℕ) : ℝ :=
  defect (p 0) (p (z.time j)) (z.mesh j) (z.mesh (j+z.lag)) x

def ShiftBill (Z : ℕ → Run Ω (FlagTiles.Label d) (Value d k J)) (K : ℕ → ℕ)
    (p : ℕ → Measure Ω) (x : Ω) (β : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j < K n,
    -(ε * Angular.block β n) ≤ signedGap (Z n) p x j ∧
    -(ε * Angular.block β n) ≤ localGain ((Z n).probe j) p x ∧
    localGain ((Z n).probe j) p x ≤ signedGap (Z n) p x j + ε * Angular.block β n

lemma transport (z : Run Ω (FlagTiles.Label d) (Value d k J)) (j : ℕ)
    (p : ℕ → Measure Ω) (x : Ω) :
    |localGain (z.probe j) p x - z.adjustment p x j| ≤
      disparity (z.probe j) (p (z.start j)) x + disparity (z.probe j) (p (z.time j)) x := by
  have h (a b c d : ℝ) : |c-d-(a-b)| ≤ |a-c| + |b-d| := by
    rw [show c-d-(a-b) = (b-d)-(a-c) by ring,add_comm |a-c|]
    exact abs_sub _ _
  exact h
    (extra (p (z.start j)) (z.mesh j) (z.read j) x)
    (extra (p (z.time j)) (z.mesh j) (z.read j) x) _ _

lemma shift [∀ i, IsFiniteMeasure (p i)] (hβ : 0 < β)
    (hh : ∀ᶠ n in atTop, ∀ j < K n,
      (Z n).Passed p x (priceAt n (many d n)) j)
    (hp : Covered Z K p x β)
    (hl : FitsAt Z K p x β (fun l _ ↦ l)) (ht : FitsAt Z K p x β (fun _ t ↦ t)) :
    ShiftBill Z K p x β := by
  intro ε he
  have hd : 0 < ε/5 := by positivity
  have hc := FlagWindows.small (g := fun n ↦ priceAt n (many d n)) hβ
    (negligible hβ (Eventually.of_forall (polynomial d))) hd
  filter_upwards [hh,hp _ hd,hl _ hd,ht _ hd,hc] with n hn ha hb hh' hc' j hj
  have hw := (transport (Z n) j p x).trans (add_le_add (hb j hj) (hh' j hj))
  obtain ⟨h₁,h₂⟩ := abs_le.mp hw
  obtain ⟨hd',hm,hu⟩ := Screen.bounds (hn j hj)
  change -(priceAt n (many d n)) ≤ signedGap (Z n) p x j at hd'
  change -(priceAt n (many d n)) ≤ (Z n).adjustment p x j at hm
  change (Z n).adjustment p x j ≤ signedGap (Z n) p x j + (Z n).predict p x j +
    2*priceAt n (many d n) at hu
  have hnn := mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) (Angular.block β n))
  exact ⟨by linarith only [hd',hc',hnn],by linarith only [hm,h₁,hc',hnn],
    by linarith only [hu,h₂,hc',ha j hj]⟩

lemma change (z : Run Ω (FlagTiles.Label d) (Value d k J)) (j : ℕ)
    (p : ℕ → Measure Ω) (x : Ω) :
    |localGain (z.probe j) p x| ≤ |z.adjustment p x j| +
      (disparity (z.probe j) (p (z.start j)) x + disparity (z.probe j) (p (z.time j)) x) := by
  have h := abs_sub_le (localGain (z.probe j) p x) (z.adjustment p x j) 0
  rw [sub_zero,sub_zero,add_comm] at h
  exact h.trans (add_le_add le_rfl (transport z j p x))

theorem accumulated (hs : Sparse Z K β)
    (h₀ : FitsAt Z K p x β (fun l _ ↦ l))
    (h₁ : FitsAt Z K p x β (fun _ t ↦ t))
    (hc : Tendsto (fun n ↦ totalCost Z K p x n / n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ localSum Z K p x n / n) atTop (𝓝 0) := by
  obtain ⟨_,C,_,hC,hk⟩ := hs
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  let δ := ε/(4*C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ*(4*C+1) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [h₀ δ hδ,h₁ δ hδ,hk,(Angular.separate hc).1.eventually
    (gt_mem_nhds (show 0 < ε/2 by positivity)),eventually_gt_atTop 0] with n hn hn' hn'' hh hpos
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hpos
  have hu : localSum Z K p x n ≤
      (∑ j ∈ range (K n), |(Z n).adjustment p x j|) + K n*(2*δ*Angular.block β n) := by
    have hem (c : ℝ) : (∑ _j ∈ range (K n), c) = K n*c := by
      rw [sum_const,card_range,nsmul_eq_mul]
    rw [localSum,← hem,← sum_add_distrib]
    exact sum_le_sum fun j hj ↦ (change (Z n) j p x).trans (add_le_add le_rfl
      (by linarith only [hn j (mem_range.mp hj),hn' j (mem_range.mp hj)]))
  have hnn : 0 ≤ localSum Z K p x n := sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hnn hn₀.le),div_lt_iff₀ hn₀]
  have hh' := (div_lt_iff₀ hn₀).mp hh
  have hlim : 2*δ*C < ε/2 := by linarith only [hd,hδ]
  linarith only [hu,hh',mul_lt_mul_of_pos_right hlim hn₀,
    mul_le_mul_of_nonneg_left hn'' hδ.le]

end Accumulate

end FieldTrials
end
