module
public import CommutingLifts.LieProportionsPeriod

/-!
# The primitive word fraction and its exponential estimate
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Series

open Radius Filter PowerSeries
open scoped Topology

theorem charge (m p n : ℕ) (hp : 2 ≤ p) (hn : n ≠ 0) :
    R ^ n / n ≤ kept (letter m p) n + 560 := by
  have hs := split_cost m p n
  rw [linear_cost R hn] at hs
  have hl := mul_le_mul_of_nonneg_left (linear_upper _ (positive m).le hn)
    (show 0 ≤ size m by linarith [two_le m])
  have he := uniform m p n hp
  unfold envelope at he
  linarith only [hs, hl, he, kept_estimate m p n, cost_upper (rej_nn m p) n]

def derived (m k : ℕ) := size m * sym m k - sym m (k+1)

def generator (m p k : ℕ) := letter m p k / point m ^ (k+1)

theorem scale_letter (m p k : ℕ) :
    letter m p k = generator m p k * point m ^ (k+1) := by
  rw [generator, div_mul_cancel₀ _ (pow_ne_zero _ (positive m).ne')]

theorem generator_rule (m p k : ℕ) :
    generator m p k = (if p ∣ k+1 then 0 else derived m k) +
      ∑ j ∈ range k, (if p ∣ j+1 then derived m j else 0) * generator m p (k-1-j) := by
  rw [generator, div_eq_iff (pow_ne_zero _ (positive m).ne'), renewal,
    add_mul, sum_mul]
  congr 1
  · by_cases h : p ∣ k+1 <;> simp [allowed, block, derived, h]
  · apply sum_congr rfl
    intro j hj
    have hlt := mem_range.mp hj
    have hpow : point m ^ (k+1) = point m ^ (j+1) * point m ^ (k-1-j+1) := by
      rw [← pow_add, show j+1+(k-1-j+1) = k+1 by omega]
    by_cases h : p ∣ j+1
    · rw [rejected, ite_eq_left h, ite_eq_left h, hpow, scale_letter]
      unfold block derived
      ring
    · simp [rejected, h]

theorem rescale_mass {n k : ℕ} (w : Fin k → Fin n) (m p : ℕ) :
    mass (letter m p) w = mass (generator m p) w * point m ^ indexSum w := by
  unfold mass indexSum
  simp_rw [scale_letter m p]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum]

theorem rescale_kept (m p n : ℕ) :
    kept (letter m p) n = kept (generator m p) n * point m ^ n := by
  unfold kept
  rw [sum_mul]
  apply sum_congr rfl
  intro w _
  unfold cyclicMass
  by_cases h : n = indexSum w.val.2
  · rw [ite_eq_left h, ite_eq_left h, rescale_mass, ← h]
    ring
  · rw [ite_eq_right h, ite_eq_right h, zero_div, zero_mul]

theorem normalized (m p n : ℕ) (hp : 2 ≤ p) (hn : n ≠ 0) :
    1 - n * kept (generator m p) n / size m ^ n ≤ 560 * (n * ((100:ℝ)/101)^n) := by
  have h := charge m p n hp hn
  rw [rescale_kept, point, div_pow, div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)] at h
  have hd : 0 < size m := by linarith [two_le m]
  have hr : 0 < R := by unfold R; norm_num
  rw [show (100:ℝ)/101 = 1 / R by unfold R; norm_num, div_pow, one_pow]
  field_simp at h ⊢
  linarith

theorem asymptotic {m p : ℕ → ℕ} (hp : ∀ n, 2 ≤ p n)
    {x : ℕ → ℝ} (hu : ∀ n, x n ≤ 1)
    (hl : ∀ n, n ≠ 0 → n * kept (generator (m n) (p n)) n / size (m n) ^ n ≤ x n) :
    Tendsto x atTop (𝓝 1) := by
  have h := (tendsto_self_mul_const_pow_of_lt_one
    (by norm_num : (0:ℝ) ≤ 100/101) (by norm_num)).const_mul (560:ℝ)
  have h' := tendsto_const_nhds (x := (1:ℝ)) |>.sub h
  rw [mul_zero, sub_zero] at h'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hb := normalized (m n) (p n) n (hp n) hn.ne'
    change 1 - 560 * ((n:ℝ) * (100/101)^n) ≤ x n
    linarith [hl n hn.ne']
  · exact Eventually.of_forall hu

/-- Pass to labels with no repeated letter. The error term is the union bound over pairs
    of slots, multiplied by the degree used in the normalization. -/
theorem multilinear {p n : ℕ} (hp : 2 ≤ p) (hn : n ≠ 0) {x : ℝ}
    (h : ∀ m, n * kept (generator m p) n / size m ^ n ≤ x + (n:ℝ)^3 / size m) :
    1 - x ≤ 560 * (n * ((100:ℝ)/101)^n) := by
  by_contra! hb
  let ε := 1 - x - 560 * (n * ((100:ℝ)/101)^n)
  have he : 0 < ε := sub_pos.mpr hb
  obtain ⟨m, hm⟩ := exists_nat_gt ((n:ℝ)^3 / ε)
  have hd : 0 < size m := by linarith [two_le m]
  have hu : (n:ℝ)^3 / size m < ε := by
    rw [div_lt_iff₀ hd, mul_comm]
    apply (div_lt_iff₀ he).mp
    unfold size
    linarith
  unfold ε at hu
  linarith [h m, normalized m p n hp hn]

theorem lie_fraction {m p n : ℕ} (hp : 2 ≤ p) (hn : n ≠ 0) {full keptDim : ℝ}
    (hpos : 0 < full) (hw : n * full ≤ size m ^ n)
    (hlo : kept (generator m p) n ≤ keptDim) (hproj : 0 ≤ keptDim) :
    1 - keptDim / full ≤ 560 * (n * ((100:ℝ)/101)^n) := by
  suffices (n:ℝ) * kept (generator m p) n / size m ^ n ≤ keptDim / full from
    (sub_le_sub_left this _).trans (normalized m p n hp hn)
  have hd : 0 < size m := by linarith [two_le m]
  rw [div_le_div_iff₀ (by positivity) hpos]
  calc
    _ = kept (generator m p) n * (n * full) := by ring
    _ ≤ keptDim * size m ^ n := mul_le_mul hlo hw (by positivity) hproj

end Series

end LieProportions

end
end CommutingLifts
