import FlagTrials.Application

/-! # Clipped errors under a one-sided root envelope -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagWindows
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open FlagTiles Angular Forecasts
open scoped Matrix.Norms.Elementwise
open FlagTrials

section Decay

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

open Finset

lemma geometric (hρ : 0 < ρ) (n : ℕ) :
    ∑ i ∈ range n, exp (-ρ)^i ≤ 1/(1-exp (-ρ)) := by
  have hp := exp_lt_one_iff.mpr (neg_neg_of_pos hρ)
  rw [geom_sum_eq hp.ne,← neg_div_neg_eq,neg_sub,neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg (exp_pos _).le _))
    (sub_nonneg.mpr hp.le)

lemma clipped {f : ℕ → ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c)
    (hf : ∀ i < n, f i ≤ 1)
    (hg : ∀ j, k+j < n → f (k+j) ≤ c * exp (-ρ)^j) :
    ∑ i ∈ range n, f i ≤ k + c * (1/(1-exp (-ρ))) := by
  have h₀ (i) (hi : i ≤ n) : ∑ j ∈ range i, f j ≤ i := by
    exact (sum_le_sum (g := fun _ ↦ (1:ℝ))
      (fun _ hj ↦ hf _ ((mem_range.mp hj).trans_le hi))).trans_eq (by simp)
  rcases le_total n k with h|h
  · have hh : 0 < 1-exp (-ρ) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    exact (h₀ n le_rfl).trans ((Nat.cast_le.mpr h).trans (le_add_of_nonneg_right (by positivity)))
  have ht : ∑ j ∈ range (n-k), f (k+j) ≤ c * (1/(1-exp (-ρ))) := by
    refine (sum_le_sum (g := fun j ↦ c * exp (-ρ)^j) fun j hj ↦ hg j
      (by have := mem_range.mp hj;omega)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (geometric hρ _) hc
  have hr := add_le_add (h₀ k h) ht
  rwa [← sum_range_add,Nat.add_sub_of_le h] at hr

/-- Logarithmic dependence on the error constant, independent of
the length of the time interval. -/
theorem geometric_tail {f : ℕ → ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c) (hh : 0 ≤ H)
    (hf : ∀ i < n, f i ≤ 1)
    (hg : ∀ i < n, f i ≤ c * exp (H-ρ*((n:ℝ)-i))) :
    ∑ i ∈ range n, f i ≤ H/ρ+1 + c * (1/(1-exp (-ρ))) := by
  let k := ⌈H/ρ⌉₊
  have hk : H ≤ (k:ℝ)*ρ := (div_le_iff₀ hρ).mp (Nat.le_ceil _)
  rw [← sum_range_reflect f n]
  refine le_trans (clipped (k := k) hρ hc (fun i hi ↦ hf _ (by omega)) ?_)
    (add_le_add (Nat.ceil_lt_add_one (div_nonneg hh hρ.le)).le le_rfl)
  intro j hj
  refine (hg _ (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [← exp_nat_mul,exp_le_exp]
  have hr : ((n-1-(k+j) : ℕ):ℝ) + 1 + (k+j:ℝ) = n := by
    exact_mod_cast (show n-1-(k+j)+1+(k+j) = n by omega)
  linarith only [hk,congrArg (fun a : ℝ ↦ ρ*a) hr,hρ]

end Decay

section Envelope

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

variable {r z : Block d} {B C : ℝ}

lemma chain (h : Gap r s B) (h' : Gap s z C) (hb : 0 ≤ B) :
    Gap r z (B*C) := fun i j hj ↦
  (h i j hj).trans ((mul_le_mul_of_nonneg_left (h' i j hj) hb).trans_eq (mul_assoc _ _ _).symm)

lemma enlarge (h : Gap r s B) (h' : B ≤ C) : Gap r s C :=
  fun i j hj ↦ (h i j hj).trans (mul_le_mul_of_nonneg_right h' (abs_nonneg _))

/-- A one-sided envelope for all the contracting roots is enough. -/
def envelope (w : ℕ → Block d) (ρ H : ℝ) (t : ℕ) :=
  ∀ j ≤ t, Gap (w t) (w j) (exp (H-ρ*((t:ℝ)-j)))

lemma to_initial (hw : envelope w ρ H t) (hρ : 0 ≤ ρ)
    (hj : j ≤ k) (hk : k ≤ t) :
    Gap (dyadic (w t)) (w j) (2*exp (H-ρ*((k:ℝ)-j))) := by
  refine enlarge (chain (rounding (dyadic_round (w t))).2 (hw j (hj.trans hk)) (by norm_num)) ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right
      (Nat.cast_le.mpr hk) _) hρ) _)) (by norm_num)

lemma to_coarse (hw : envelope w ρ H u) (hρ : 0 ≤ ρ) (ht : t ≤ u) :
    Gap (dyadic (w u)) (dyadic (w t)) (4*exp H) := by
  have h₁ := to_initial hw hρ ht le_rfl
  have h₂ := chain h₁ (rounding (dyadic_round (w t))).1 (by positivity)
  apply enlarge h₂
  have hh : exp (H-ρ*((u:ℝ)-t)) ≤ exp H :=
    exp_le_exp.mpr (sub_le_self _ (mul_nonneg hρ
      (sub_nonneg.mpr (Nat.cast_le.mpr ht))))
  linarith only [hh]

def constant (d : ℕ) := 2*d*FlagTiles.size d

lemma constant_nn (d : ℕ) : 0 ≤ constant d :=
  mul_nonneg (by positivity) (zero_le_one.trans (size_ge d))

lemma product_price (d : ℕ) (B H : ℝ) :
    (d:ℝ)*(exp H*(2*exp (H-B)*FlagTiles.size d)) =
      constant d * exp (2*H-B) := by
  rw [show 2*H-B = H + (H-B) by ring,exp_add,constant]
  ring

omit [MeasurableSpace Ω] in
lemma miss_one (hx : connected P F v a T x)
    (hw : envelope (widths P v a T x) ρ H t) (hρ : 0 ≤ ρ)
    (hj : j ≤ k) (hk : k ≤ t) (hb : burden F (T^[j] x) ≤ exp H) :
    errorAt P F v a T x (dyadic (widths P v a T x t)) j ≤
      constant d * exp (2*H-ρ*((k:ℝ)-j)) := by
  rw [← product_price]
  exact FlagTiles.predict (hx j) (lower_of hx) (to_initial hw hρ hj hk)
    (by positivity) ((burden_bound F _).mono hb) (exp_pos _).le

end Envelope

section Windows

variable {d : ℕ} {X : Frame d} {Ω Y A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {F : Ω → Frame d} {s : Block d} {i j k n : ℕ} {x : Ω}
    {b c ε δ : ℝ}

variable {P : Plans d Y A} {e : Block d} {ρ R q : ℝ}

variable {w : ℕ → Block d} {t u : ℕ} {H m : ℝ}

open Finset

lemma trial_miss (P : Plans d Y A) (hF : BorelFrame F)
    (v : Ω → Y) (a : Ω → A) (T : Ω → Ω) (x : Ω) (s : Block d) (i k : ℕ) :
    (trial P hF s i (k-i)).miss v (observe F) a T x =
      ∑ j ∈ range (k-i), min 1 (errorAt P F v a T x s (i+j)) := rfl

def trackingCost (d : ℕ) (ρ H : ℝ) :=
  2*H/ρ+1 + constant d * (1/(1-exp (-ρ)))

lemma real_length (hik : i ≤ k) (j : ℕ) :
    (k:ℝ) - ((i+j:ℕ):ℝ) = (((k-i:ℕ):ℝ)-j) := by
  rw [Nat.cast_sub hik,Nat.cast_add]
  ring

/-- The later resolution may be arbitrarily far beyond the interval.
There is no cost proportional to either length. -/
theorem window (hF : BorelFrame F) (hx : connected P F v a T x)
    (hw : envelope (widths P v a T x) ρ H t) (hρ : 0 < ρ) (hh : 0 ≤ H)
    (hik : i ≤ k) (hk : k ≤ t)
    (hb : ∀ j, i ≤ j → j < k → burden F (T^[j] x) ≤ exp H) :
    (trial P hF (dyadic (widths P v a T x t)) i (k-i)).miss v (observe F) a T x ≤
      trackingCost d ρ H := by
  rw [trial_miss]
  apply geometric_tail hρ (constant_nn d) (by positivity) (fun _ _ ↦ min_le_left _ _)
  intro j hj
  have hj' : i+j < k := by omega
  have h₁ := miss_one hx hw hρ.le hj'.le hk (hb _ (Nat.le_add_right _ _) hj')
  rw [real_length hik] at h₁
  exact le_trans (min_le_right _ _) h₁

lemma center_turn (z : Powers d) (X : Frame d) :
    turn (power (centered z)) X = turn (power z) X := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  rw [turn_entry,turn_entry,center_root]

lemma equal_trial {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    {L M : Panel Ω Y A Z U} (h₁ : L.start = M.start) (h₂ : L.span = M.span)
    (h₃ : L.label = M.label) (h₄ : L.guess = M.guess) : L = M := by
  cases L
  cases M
  simp_all

lemma center_trial (P : Plans d Y A) (hF : BorelFrame F) (z : Powers d) (i k : ℕ) :
    trial P hF (power (centered z)) i k = trial P hF (power z) i k := by
  refine equal_trial rfl rfl (center_report z F) ?_
  funext u j y
  simp only [FlagTrials.trial,FlagTiles.estimate,FlagTiles.anchor,center_turn]

end Windows

end FlagWindows
end
