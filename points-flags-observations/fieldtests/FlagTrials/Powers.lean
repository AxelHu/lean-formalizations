import FlagTrials.Upper

/-! # Removing a common scalar and rounding the actual widths -/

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

section Powers

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

abbrev Powers (d : ℕ) := Fin d → ℤ
def power (z : Powers d) : Block d := fun i ↦ exp (-(z i:ℝ) * log 2)
def origin (z : Powers d) := if hd : 0 < d then z ⟨0,hd⟩ else 0
def centered (z : Powers d) : Powers d := fun i ↦ z i - origin z

lemma power_root (z : Powers d) (i j : Fin d) :
    root (power z) i j = exp (-((z i:ℝ)-z j)*log 2) := by
  simp only [root,power,unitEntry,if_neg (exp_ne_zero _),← exp_neg,← exp_add]
  congr 1
  ring

lemma center_root (z : Powers d) (i j : Fin d) :
    root (power (centered z)) i j = root (power z) i j := by
  rw [power_root,power_root]
  unfold centered
  push_cast
  ring_nf

lemma center_scale (z : Powers d) (X : Frame d) :
    FlagTiles.scale (power (centered z)) X = FlagTiles.scale (power z) X := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  apply mul_left_cancel₀ (root_ne (power (centered z)) i j)
  rw [scale_entry,center_root,scale_entry]

omit [MeasurableSpace Ω] in
lemma center_report (z : Powers d) (F : Ω → Frame d) :
    report F (power (centered z)) = report F (power z) := by
  funext x
  simp only [report,FlagTiles.mesh,center_scale]

def short (n : ℕ) (z : Powers d) :=
  ∀ i, |z i| ≤ (n:ℤ)^2

lemma short_center {z : ℕ → Powers d} (h : approach (fun n ↦ power (z n)) e) :
    ∀ᶠ n in atTop, short n (centered (z n)) := by
  have ht : 0 < log 2 := log_pos (by norm_num)
  unfold short
  refine eventually_all.mpr fun i ↦ ?_
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  let j : Fin d := ⟨0,hd⟩
  have hz (n : ℕ) : centered (z n) i = z n i - z n j := by
    rw [centered,origin,dif_pos hd]
  by_cases hij : j < i
  · have hj := (h i j hij).abs.eventually
      (gt_mem_nhds (lt_add_one |-(e i - e j)|))
    filter_upwards [hj,free_const (|-(e i - e j)|+1) ht,eventually_gt_atTop 0] with n hn h₀ h₁
    change |log |root (power (z n)) i j| / n| < _ at hn
    rw [power_root,abs_of_pos (exp_pos _),log_exp,abs_div,abs_mul,abs_neg,
      abs_of_pos ht,abs_of_pos (by positivity : 0 < (n:ℝ))] at hn
    have ha := (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp (hn.trans h₀)
    rw [hz]
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_abs,Int.cast_sub,Int.cast_pow,Int.cast_natCast]
    exact le_of_mul_le_mul_right (ha.le.trans_eq (by ring)) ht
  have he : j = i := le_antisymm (show 0 ≤ i.val from Nat.zero_le _) (le_of_not_gt hij)
  exact Eventually.of_forall fun n ↦ by rw [hz,he,sub_self,abs_zero];positivity

end Powers

section Rounded

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t : Block d}

lemma logarithmic (h : Gap s t 2) {i j : Fin d} (hij : j < i) :
    log |root s i j| ≤ log 2 + log |root t i j| := by
  rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (abs_ne_zero.mpr (root_ne t i j))]
  exact log_le_log (abs_pos.mpr (root_ne _ _ _)) (h _ _ hij)

theorem rounded_approach (h : approach w e) :
    approach (fun n ↦ dyadic (w n)) e := by
  intro i j hij
  have hh := h i j hij
  have h₁ : Tendsto (fun n : ℕ ↦ log 2 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ := hh.sub h₁
  have h₃ := h₁.add hh
  rw [sub_zero] at h₂
  rw [zero_add] at h₃
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₂ h₃
  · intro n
    simp only [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    linarith only [logarithmic (rounding (dyadic_round (w n))).1 hij]
  · intro n
    simp only [← add_div]
    exact div_le_div_of_nonneg_right (logarithmic (rounding (dyadic_round (w n))).2 hij)
      (Nat.cast_nonneg _)

lemma approximate (h : approach w e) (hd : 0 < δ) :
    ∀ᶠ n in atTop, Gap (nominal e n) (w n) (exp (δ*n)) ∧
      Gap (w n) (nominal e n) (exp (δ*n)) := by
  filter_upwards [uniform h hd] with n hn
  constructor
  · apply log_gap
    intro i j hij
    rw [nominal_log]
    linarith only [(abs_le.mp (hn i j hij n le_rfl)).1]
  · apply log_gap
    intro i j hij
    rw [nominal_log]
    linarith only [(abs_le.mp (hn i j hij n le_rfl)).2]

def base (d : ℕ) := FlagTiles.price d 1 + (d:ℝ)^2 * log (1+FlagTiles.diameter d)

lemma rescale_price (d : ℕ) (hc : 0 ≤ c) :
    FlagTiles.price d (1+exp c * FlagTiles.diameter d) ≤ base d + (d:ℝ)^2*c := by
  have h := diameter_nn d
  have he : 1+exp c * FlagTiles.diameter d ≤ exp c * (1+FlagTiles.diameter d) := by
    rw [mul_add,mul_one]
    exact add_le_add (one_le_exp hc) le_rfl
  refine (FlagTiles.price_le (le_add_of_nonneg_right (by positivity))).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) he) (sq_nonneg (d:ℝ)))).trans_eq ?_
  rw [log_mul (by positivity) (by positivity),log_exp]
  unfold base
  ring

end Rounded

end FlagTrials
end
