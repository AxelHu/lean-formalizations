import JumpEvents
import StripSum

/-!
A bound for every interval at the earlier time gives a strictly
smaller bound at the later time, at a smaller spatial scale.
-/

noncomputable section
namespace FlagRecovery.SmallBall
open MeasureTheory Set Filter
open scoped Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {D Z : Ω → ℝ} {C M R q : ℝ}

def Cover (μ : Measure Ω) (Z : Ω → ℝ) (W q : ℝ) : Prop :=
  ∀ y : ℝ, μ.real {x | |Z x - y| ≤ W} ≤ q

def band (Z : Ω → ℝ) (W : ℝ) : Set Ω := {x | |Z x| ≤ W}

def factor (C : ℝ) := 1-1/(2*C)

namespace Cover

theorem shells (u : Cover μ Z (M*R) q) (n : ℝ) :
    μ.real (band Z ((n+1)*(M*R)) \ band Z (n*(M*R))) ≤ 2*q := by
  let B := fun y : ℝ => {x | |Z x - y| ≤ M*R}
  have h : band Z ((n+1)*(M*R)) \ band Z (n*(M*R)) ⊆
      B (n*(M*R)) ∪ B (-(n*(M*R))) := by
    intro x hx
    obtain ⟨a,b⟩ := hx
    change |Z x| ≤ (n+1)*(M*R) at a
    change ¬ |Z x| ≤ n*(M*R) at b
    rcases abs_choice (Z x) with e|e
    · left
      change |Z x - n*(M*R)| ≤ M*R
      rw [e] at a b
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · right
      change |Z x - -(n*(M*R))| ≤ M*R
      rw [e] at a b
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine (measureReal_mono h).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (u _) (u _)

omit [IsFiniteMeasure μ] in
theorem translate (u : Cover μ Z R q) (y : ℝ) :
    Cover μ (fun x => Z x-y) R q := by
  intro z
  simp_rw [sub_sub]
  exact u _

end Cover

namespace Jump
variable (j : Jump μ m D C R) (hz : Measurable[m] Z)
include j hz

theorem partial_sum (c : 1 ≤ C) (r : 0 < R) (a : 2 ≤ M)
    (u : Cover μ Z (M*R) q) (q₀ : 0 ≤ q) (k : ℕ) :
    μ.real (band Z ((k+1 : ℝ)*(M*R)) ∩ hit D Z R) ≤
      (1 - 1/C + savings C M (k+1)) * q := by
  have cp : 0 < C := by linarith
  have mp : 0 < M := by linarith
  have read : ∀ T, MeasurableSet[m] (band Z T) := fun T => Occupation.band_measurable T hz
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul, savings, div_one, sub_self, mul_zero, add_zero]
    have v : μ.real (band Z (M*R)) ≤ q := by simpa [band] using u 0
    have b : 1/C ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg M]
    exact (j.near hz (read _) cp r).trans
      (mul_le_mul_of_nonneg_left v (sub_nonneg.mpr b))
  | succ k ih =>
    rw [Nat.cast_succ]
    let n := (k+1 : ℝ)
    have np : 1 ≤ n := by unfold n; simp
    let B := band Z (n*(M*R))
    let E := band Z ((n+1)*(M*R))
    have ss : E ∩ hit D Z R ⊆ (B ∩ hit D Z R) ∪ ((E \ B) ∩ hit D Z R) := by
      intro x hx
      by_cases h : x ∈ B
      · exact Or.inl ⟨h,hx.2⟩
      · exact Or.inr ⟨⟨hx.1,h⟩,hx.2⟩
    have d : 2 ≤ n*M := by nlinarith only [np,a]
    have shell : MeasurableSet[m] (E \ B) := (read _).diff (read _)
    have v := j.strip hz shell r d (by
      intro x hx
      rw [mul_assoc]
      exact (not_le.mp (show ¬ |Z x| ≤ n*(M*R) from hx.2)).le)
    refine (measureReal_mono ss).trans ((measureReal_union_le _ _).trans ?_)
    have g := v.trans (mul_le_mul_of_nonneg_left (u.shells n) (by positivity))
    apply le_trans (add_le_add ih g)
    change (1 - 1/C + savings C M n) * q + _ ≤
      (1 - 1/C + savings C M (n+1)) * q
    linarith only [mul_le_mul_of_nonneg_right (next_strip cp mp np) q₀]

theorem contract (c : 1 ≤ C) (r : 0 < R) (h : M = 8*C)
    (u : Cover μ Z (M*R) q) (q₀ : 0 ≤ q) :
    μ.real (hit D Z R) ≤ factor C * q := by
  let A := fun k : ℕ => band Z ((k+1 : ℝ)*(M*R)) ∩ hit D Z R
  have a : 2 ≤ M := by linarith
  have w : 0 < M*R := mul_pos (by linarith) r
  have mono : Monotone A := by
    intro k l kl x hx
    exact ⟨le_trans hx.1 (mul_le_mul_of_nonneg_right (by gcongr) w.le), hx.2⟩
  have all : (⋃ k, A k) = hit D Z R := by
    ext x
    rw [mem_iUnion]
    refine ⟨fun ⟨_,hx⟩ => hx.2, fun hx => ?_⟩
    obtain ⟨k,hk⟩ := exists_nat_gt (|Z x| / (M*R))
    refine ⟨k,?_,hx⟩
    change |Z x| ≤ _
    linarith only [(div_lt_iff₀ w).mp hk,w]
  have t := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) mono)
  rw [all] at t
  apply le_of_tendsto t
  filter_upwards with k
  refine (j.partial_sum hz c r a u q₀ k).trans ?_
  apply mul_le_mul_of_nonneg_right _ q₀
  unfold factor
  have aux := savings_limit c h (show (0:ℝ) < (k:ℝ)+1 by positivity)
  have cp : 0 < C := by linarith
  field_simp at aux ⊢
  linarith only [aux]

end Jump
end FlagRecovery.SmallBall
