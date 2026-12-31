import LocalTiles.Prices

/-! # Paying the geometric costs on the short scale -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Margins

variable {d n k : ℕ} {H δ ε C a b m χ ρ σ τ : ℝ}

variable {β η : ℝ}

structure Margin (d : ℕ) (η σ τ χ ε : ℝ) : Prop where
  pos : 0 < η
  anchor : 3*η < σ
  scalar : (premium d + 1)*η < τ-χ
  cost : 3*(d:ℝ)^2*η < ε

lemma available (d : ℕ) (hσ : 0 < σ) (hτ : χ < τ) (he : 0 < ε) :
    ∃ η, Margin d η σ τ χ ε := by
  have hh (a b : ℝ) (hb : 0 < b) : ∀ᶠ η in 𝓝[>] (0:ℝ), a*η < b :=
    ((tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.const_mul a)).eventually
      (gt_mem_nhds (by simpa using hb : a*id (0:ℝ) < b)))
  obtain ⟨η,h₁,h₂,h₃,h₄⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    ((hh 3 σ hσ).and ((hh (premium d+1) (τ-χ) (sub_pos.mpr hτ)).and
      (hh (3*(d:ℝ)^2) ε he)))).exists
  exact ⟨η,h₁,h₂,h₃,h₄⟩

lemma eventually_exponential (hβ : 0 < β) (C : ℝ) (ha : a < b) :
    ∀ᶠ n in atTop,
      C*exp (a*Angular.block β n) < exp (b*Angular.block β n) := by
  let D := max C 1
  have hd : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  have h : 0 < (b-a)/2 := by linarith
  filter_upwards [FlagWindows.free hβ (log D) h,Angular.large_block hβ] with n hn hm
  have hh : 0 < (Angular.block β n:ℝ) := by exact_mod_cast hm.1
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left C 1) (exp_pos _).le)
  change D * exp _ < _
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul hd.ne' (exp_pos _).ne',
    log_exp,log_exp]
  linarith only [hn,mul_pos h hh]

end Margins

section Room

variable {d n k : ℕ} {H δ ε C a b m χ ρ σ τ : ℝ}

variable {β η : ℝ}

def relativeGap (η σ m : ℝ) := 4 * exp (η*m - σ*m)

structure Room (d n k : ℕ) (η σ τ χ ε m : ℝ) : Prop where
  shrink : relativeGap η σ m ≤ 1
  anchor : ChartMove.anchorLimit d (relativeGap η σ m) (exp (η*m)) ≤ 1/2
  read : width d (exp (η*m)) (relativeGap η τ m * 2) < exp (-χ*m)
  cost : bill d n k (exp (η*m)) 2 (4*exp (η*m)) ≤ ε*m

lemma room (n k : ℕ) (h : Margin d η σ τ χ ε) (hβ : 0 < β) :
    ∀ᶠ N in atTop, Room d n k η σ τ χ ε (Angular.block β N) := by
  have hs : η-σ < 0 := by linarith only [h.pos,h.anchor]
  have ha : 3*η-σ < 0 := by linarith only [h.anchor]
  have ht : (premium d + 1)*η-τ < -χ := by linarith only [h.scalar]
  filter_upwards [eventually_exponential hβ 4 hs,
    eventually_exponential hβ (2*ChartMove.anchorLimit d 4 1) ha,
    eventually_exponential hβ (width d 1 8) ht,
    FlagWindows.free hβ (fixedBill d n k) (sub_pos.mpr h.cost)] with N hu hv hw hp
  let m := (Angular.block β N:ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have he : 0 ≤ η*m := mul_nonneg h.pos.le hm
  constructor
  · rw [relativeGap,← sub_mul]
    simpa only [zero_mul,exp_zero] using hu.le
  · rw [relativeGap,anchor_rate]
    rw [sub_mul,zero_mul,exp_zero,mul_assoc] at hv
    change ChartMove.anchorLimit d 4 1 * exp (3*(η*m)-σ*m) ≤ 1/2
    rw [← mul_assoc 3]
    linarith only [hv]
  · refine (width_rate d he (τ*m)).trans_lt ?_
    rw [sub_mul,mul_assoc] at hw
    exact hw
  refine (bill_rate d n k he).trans ?_
  linarith only [hp]

end Room

end LocalTiles
end
