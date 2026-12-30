import GridOccupation

/-! A bounded correction may be added to the martingale. All integer
horizons are allowed, not just the mesh used to prove summability. -/

noncomputable section
namespace FlagRecovery.Occupation
open Filter Finset Set MeasureTheory
open scoped Topology

def nextIndex (n : ℕ) := Nat.log 16 n + 1

theorem past_all : Tendsto nextIndex atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (16^k), eventually_gt_atTop 0] with n hn np
  exact Nat.le_succ_of_le ((Nat.le_log_iff_pow_le (b := 16) (by decide) np.ne').mpr hn)

theorem enclose (n : ℕ) : n ≤ 16 ^ nextIndex n :=
  (Nat.lt_pow_succ_log_self (b := 16) (by decide) n).le

theorem stretch {n : ℕ} (h : 0 < n) : (16:ℝ)^nextIndex n ≤ 16*n := by
  unfold nextIndex
  rw [pow_succ, mul_comm]
  exact_mod_cast Nat.mul_le_mul_left 16 (Nat.pow_log_le_self 16 h.ne')

variable {Ω : Type*} {X Y : ℕ → Ω → ℝ} {A D : ℝ}

theorem subcount {x : Ω} (bound : ∀ i, |X i x - Y i x| ≤ D)
    (size : D + 1 ≤ A) {n : ℕ} {r : ℝ} (radius : r^4 ≤ n) :
    visits Y n r x ≤ visits X (16^nextIndex n) (A * 2^nextIndex n) x := by
  have rad : r ≤ (2:ℝ)^nextIndex n := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h (by positivity) (by decide : (4:ℕ) ≠ 0)
    have eq : ((2:ℝ)^nextIndex n)^4 = (16:ℝ)^nextIndex n := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [eq] at hp
    exact (hp.not_ge (radius.trans (by exact_mod_cast enclose n)))
  have dp : 0 ≤ D := (abs_nonneg _).trans (bound 0)
  have d : D ≤ D * 2^nextIndex n := le_mul_of_one_le_right dp (one_le_pow₀ (by norm_num))
  have add : D+r ≤ A*2^nextIndex n := by
    linarith only [d, rad, mul_le_mul_of_nonneg_right size
      (show (0:ℝ) ≤ 2^nextIndex n by positivity)]
  refine (expand (enclose n) le_rfl Y x).trans ?_
  apply sum_le_sum
  intro i _
  simp only [indicator, mem_setOf_eq, Pi.one_apply]
  have sub : |X i x| ≤ |X i x-Y i x| + |Y i x| := by
    simpa using abs_add_le (X i x-Y i x) (Y i x)
  split_ifs <;> linarith [bound i]

theorem interpolate {x : Ω} (bound : ∀ i, |X i x-Y i x| ≤ D)
    (size : D+1 ≤ A) (r : ℕ → ℝ) (radius : ∀ n, r n ^ 4 ≤ n)
    (grid : Tendsto (fun k : ℕ => visits X (16^k) (A*2^k) x / (16:ℝ)^k) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => visits Y n (r n) x / n) atTop (𝓝 0) := by
  have upper := (grid.comp past_all).const_mul (16:ℝ)
  rw [mul_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (nonnegative _ _ _ _) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ visits X (16^nextIndex n) (A*2^nextIndex n) x * (16*n) :=
        mul_le_mul (subcount bound size (radius n)) (stretch hn) (by positivity)
          (nonnegative _ _ _ _)
      _ = _ := by ring

theorem sparse [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : ℕ} {v B C : ℝ} (h : Blocks μ X l v C B)
    (vp : 0 < v) (bp : 0 ≤ B) (ap : 0 < A) (large : 2*C ≤ v*A^2)
    (size : D+1 ≤ A) (bound : ∀ᵐ x ∂μ, ∀ i, |X i x-Y i x| ≤ D) :
    ∀ᵐ x ∂μ, ∀ r : ℕ → ℝ, (∀ n, r n ^ 4 ≤ n) →
      Tendsto (fun n : ℕ => visits Y n (r n) x / n) atTop (𝓝 0) := by
  filter_upwards [bound,h.mesh ap vp bp large] with x hx hm
  exact fun r hr => interpolate hx size r hr hm

end FlagRecovery.Occupation
