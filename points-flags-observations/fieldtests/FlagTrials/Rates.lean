import FlagTrials.Trials

/-! # Early prediction and late comparison from relative rates alone -/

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

section Rates

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {t : Block d} {e : Block d} {w : ℕ → Block d} {ρ R q : ℝ}

def nominal (e : Block d) (n : ℕ) : Block d := fun i ↦ exp (-e i * n)

def approach (w : ℕ → Block d) (e : Block d) :=
  ∀ i j : Fin d, j < i →
    Tendsto (fun n ↦ log |root (w n) i j| / n) atTop (𝓝 (-(e i - e j)))

def spread (e : Block d) (ρ R : ℝ) :=
  ∀ i j : Fin d, j < i → ρ ≤ e i - e j ∧ e i - e j ≤ R

lemma spread_exists (he : StrictMono e) : ∃ ρ R, 0 < ρ ∧ 0 < R ∧ spread e ρ R := by
  have h : ∀ᶠ n : ℕ in atTop, spread e (1/((n:ℝ)+1)) (n+1) := by
    unfold spread
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases h : j < i
    · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (ge_mem_nhds (sub_pos.mpr (he h))),
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (e i - e j))]
        with n h₁ h₂ _
      exact ⟨h₁,h₂.trans (le_add_of_nonneg_right zero_le_one)⟩
    · exact Eventually.of_forall fun _ hh ↦ (h hh).elim
  obtain ⟨n,hn⟩ := h.exists
  exact ⟨_,_,by positivity,by positivity,hn⟩

lemma log_root (hs : ∀ i, s i ≠ 0) (i j : Fin d) :
    log |root s i j| = log |s i| - log |s j| := by
  simp only [root,unitEntry,if_neg (hs _),abs_mul,abs_inv,
    log_mul (abs_ne_zero.mpr (hs i)) (inv_ne_zero (abs_ne_zero.mpr (hs j))),
    log_inv,sub_eq_add_neg]

lemma nominal_log (e : Block d) (n : ℕ) (i j : Fin d) :
    log |root (nominal e n) i j| = -(e i - e j) * n := by
  rw [log_root (s := nominal e n) (fun _ ↦ exp_ne_zero _)]
  simp only [nominal,abs_of_pos (exp_pos _),log_exp]
  ring

theorem nominal_approach (e : Block d) : approach (nominal e) e := by
  intro i j _
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [nominal_log,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)]

lemma log_gap (h : ∀ i j, j < i → log |root t i j| ≤ b + log |root s i j|) :
    Gap t s (exp b) := by
  intro i j hji
  rw [← log_le_log_iff (abs_pos.mpr (root_ne t i j))
    (mul_pos (exp_pos _) (abs_pos.mpr (root_ne s i j))),
    log_mul (exp_ne_zero _) (abs_ne_zero.mpr (root_ne s i j)),log_exp]
  exact h i j hji

end Rates

section Gaps

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {t e : Block d} {w : ℕ → Block d} {ρ R q : ℝ}

def accurate (w : ℕ → Block d) (e : Block d) (δ : ℝ) (n : ℕ) :=
  ∀ i j : Fin d, j < i → ∀ k : ℕ, k ≤ n →
    |log |root (w k) i j| - -(e i - e j) * k| ≤ δ*n

lemma uniform (h : approach w e) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, accurate w e δ n := by
  unfold accurate
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases hi : j < i
  · filter_upwards [uniform_prefix (h i j hi) zero_le_one hδ] with n hn _ k hk
    exact hn k (by rw [one_mul];exact_mod_cast hk)
  exact Eventually.of_forall fun _ hh ↦ (hi hh).elim

theorem early (hs : spread e ρ R) (hρ : 0 < ρ) (hkn : k ≤ n)
    (hu : (k:ℝ) ≤ q*n) (h : accurate w e (ρ*(1-q)/2) n) :
    Gap (nominal e n) (w k) (exp (-(ρ*(1-q)/2*n))) := by
  apply log_gap
  intro i j hij
  rw [nominal_log]
  have hm := mul_le_mul_of_nonneg_right (hs i j hij).1
    (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hkn))
  linarith only [(abs_le.mp (h i j hij k hkn)).1,hm,mul_le_mul_of_nonneg_left hu hρ.le]

theorem late (hs : spread e ρ R) (hR : 0 < R) (hkn : k ≤ n)
    (hu : (1-δ)*n ≤ (k:ℝ)) (h : accurate w e δ n) :
    Gap (w k) (nominal e n) (exp ((R+1)*δ*n)) := by
  apply log_gap
  intro i j hij
  rw [nominal_log]
  have hm := mul_le_mul_of_nonneg_right (hs i j hij).2
    (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hkn))
  linarith only [(abs_le.mp (h i j hij k hkn)).2,hm,mul_le_mul_of_nonneg_left hu hR.le]

end Gaps

end FlagTrials
end
