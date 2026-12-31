import FlagTrials.Rates
import FlagTrials.Visits

/-! # Approximating the full flag along every initial segment -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTrials
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise

section Paths

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

def widths (P : Plans d Y A) (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (x : Ω) (k : ℕ) :=
  (P k).s (past v a T k x)

def connected (P : Plans d Y A) (F : Ω → Frame d) (v : Ω → Y) (a : Ω → A)
    (T : Ω → Ω) (x : Ω) :=
  ∀ j : ℕ, Join (F x) ((P j).K (past v a T j x)) (F (T^[j] x)) (widths P v a T x j)

omit [MeasurableSpace Ω] in
lemma lower_of (h : connected P F v a T x) : CutRecovery.Lower (F x) :=
  output_lower (h 0)

def charge (d : ℕ) (c : ℝ) (n : ℕ) := (d:ℝ) * (exp (-(c*n)) * FlagTiles.size d)

lemma charge_nn (d : ℕ) (c : ℝ) (n : ℕ) : 0 ≤ charge d c n :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (exp_pos _).le
    (zero_le_one.trans (size_ge d)))

lemma charge_small (d : ℕ) (hc : 0 < c) :
    Tendsto (charge d c) atTop (𝓝 0) := by
  simpa only [charge,zero_mul,mul_zero] using ((decay hc).mul_const (FlagTiles.size d)).const_mul (d:ℝ)

open Finset

lemma reorder_charge (c b : ℝ) (d n : ℕ) :
    (d:ℝ)*(b*(exp (-(c*n))*FlagTiles.size d)) = charge d c n * b := by
  unfold charge
  ring

lemma prefix_miss (P : Plans d Y A) (hF : BorelFrame F) (s : Block d)
    (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (x : Ω) (hk : k ≤ n) :
    (trial P hF s 0 k).miss v (observe F) a T x ≤
      (trial P hF s 0 n).miss v (observe F) a T x := by
  simp only [Panel.miss,trial]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk)
    fun _ _ _ ↦ le_min zero_le_one dist_nonneg

end Paths

section Forecast

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

open Finset

def errorAt (P : Plans d Y A) (F : Ω → Frame d) (v : Ω → Y) (a : Ω → A) (T : Ω → Ω)
    (x : Ω) (s : Block d) (i : ℕ) :=
  dist (picture (F (T^[i] x)))
    (FlagTiles.estimate ((P i).K (past v a T i x)) (widths P v a T x i) s (report F s x))

lemma total_miss (P : Plans d Y A) (hF : BorelFrame F)
    (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (x : Ω) (s : Block d) (n : ℕ) :
    (trial P hF s 0 n).miss v (observe F) a T x =
      ∑ i ∈ range n, min 1 (errorAt P F v a T x s i) := by
  change (∑ i ∈ range n, min 1 (errorAt P F v a T x s (0+i))) = _
  simp only [zero_add]

omit [MeasurableSpace Ω] in
lemma error_at (h : connected P F v a T x)
    (hs : spread e ρ R) (hρ : 0 < ρ) (hi : i ≤ n) (hiq : (i:ℝ) ≤ q*n)
    (hu : accurate (widths P v a T x) e (ρ*(1-q)/2) n) :
    errorAt P F v a T x (nominal e n) i ≤
      charge d (ρ*(1-q)/2) n * burden F (T^[i] x) := by
  have ht := early hs hρ hi hiq hu
  rw [← reorder_charge]
  exact FlagTiles.predict (h i) (lower_of h) ht (exp_pos _).le
    (burden_bound F (T^[i] x)) (burden_nn F _)

lemma shortened (hF : BorelFrame F) (h : connected P F v a T x)
    (hs : spread e ρ R) (hρ : 0 < ρ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : accurate (widths P v a T x) e (ρ*(1-q)/2) n) :
    (trial P hF (nominal e n) 0 n).miss v (observe F) a T x ≤
      bill F T x (charge d (ρ*(1-q)/2) n) n + ((1-q)*n+1) := by
  obtain ⟨hk,hk',ht⟩ := segment_le hq hq' n
  rw [total_miss]
  apply le_trans _ (add_le_add le_rfl ht)
  apply truncate_tail (b := fun i ↦ min 1 (charge d (ρ*(1-q)/2) n * burden F (T^[i] x)))
    hk (fun _ ↦ min_le_left _ _)
  · exact fun i ↦ le_min zero_le_one (mul_nonneg (charge_nn _ _ _) (burden_nn F _))
  intro i hi
  exact min_le_min le_rfl (error_at h hs hρ (hi.le.trans hk)
    ((Nat.cast_le.mpr hi.le).trans hk') hu)

end Forecast

section Tracking

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable [IsProbabilityMeasure μ]

theorem small_miss (ht : Ergodic T μ) (hF : BorelFrame F)
    (h : ∀ᵐ x ∂μ, connected P F v a T x)
    (hu : ∀ᵐ x ∂μ, approach (widths P v a T x) e) (he : StrictMono e) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ k ≤ n, (trial P hF (nominal e n) 0 k).miss v (observe F) a T x ≤ ε*n := by
  obtain ⟨ρ,R,hρ,_,hs⟩ := spread_exists he
  filter_upwards [small_bills ht hF,h,hu] with x hx h₀ h₁
  intro ε hε
  let q := 1 - min 1 (ε/3)
  have hq : 0 ≤ q := sub_nonneg.mpr (min_le_left _ _)
  have hq' : q < 1 := sub_lt_self _ (by positivity)
  have hq'' : 1-q ≤ ε/3 := by
    rw [show 1-q = min 1 (ε/3) by unfold q; ring]
    exact min_le_right _ _
  have hd : 0 < ρ*(1-q)/2 := by have := sub_pos.mpr hq';positivity
  have hf := hx (ε/3) (by positivity) _ (charge_small d hd)
  have hj := (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < ε/3)).eventually
    (eventually_ge_atTop 1)
  filter_upwards [hf,uniform h₁ hd,hj] with n hn hn' hp k hk
  refine (prefix_miss P hF _ v a T x hk).trans ((shortened hF h₀ hs hρ hq hq'.le hn').trans ?_)
  have hp' : 1 ≤ ε/3*n := hp
  linarith only [hn,hp',mul_le_mul_of_nonneg_right hq'' (Nat.cast_nonneg (α := ℝ) n)]

end Tracking

end FlagTrials
end
