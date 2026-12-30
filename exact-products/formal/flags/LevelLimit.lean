import LevelKernel

/-!
A one-sided ratio bound suffices in the curve estimate. For the
dyadic mass levels take r equal to the reciprocal of sqrt 2.
-/

noncomputable section
namespace FlagRecovery.Level
open Real Finset

variable {r : ℝ} (H : ℕ)
  {m v : ℕ → ℝ} (mp : ∀ i, 0 ≤ m i) (vp : ∀ i, 0 ≤ v i)
  (ms : Summable m) (vs : Summable v)

def weight (r : ℝ) (H : ℕ) (m v : ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if p.2 ≤ p.1+H then
    (r^p.1 / r^p.2) * (√(m p.1) * √(v p.2))
  else 0

theorem scaled (rp : 0 < r) (p : ℕ × ℕ) :
    r^H * weight r H m v p = kernel r H p.1 p.2 * (√(m p.1) * √(v p.2)) := by
  unfold weight kernel
  split
  next le =>
    rw [← mul_assoc,← mul_div_assoc,mul_comm (r^H),← pow_add]
    congr 1
    exact (div_eq_iff (by positivity)).mpr (by rw [← pow_add, Nat.sub_add_cancel le])
  simp

include mp vp ms vs in
theorem finite (rp : 0 < r) (rs : r < 1) (A : Finset (ℕ × ℕ)) :
    (∑ p ∈ A, weight r H m v p) ≤
    ((1-r)⁻¹ * (√(∑' s, m s) * √(∑' t, v t))) / r^H := by
  let S := A.image Prod.fst
  let T := A.image Prod.snd
  have sub : A ⊆ S ×ˢ T := fun _ hp =>
    mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  apply (le_div_iff₀ (by positivity : 0 < r^H)).mpr
  rw [mul_comm, mul_sum]
  simp_rw [scaled H rp]
  refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans
    ((rectangle rp.le rs H mp vp S T).trans ?_)
  · intro p _ _
    exact mul_nonneg (positive rp.le H _ _) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sub_nonneg.mpr rs.le))
  exact mul_le_mul (sqrt_le_sqrt (ms.sum_le_tsum S (fun i _ => mp i)))
    (sqrt_le_sqrt (vs.sum_le_tsum T (fun i _ => vp i))) (sqrt_nonneg _) (sqrt_nonneg _)

include mp vp ms vs in
theorem tiers (rp : 0 < r) (rs : r < 1) :
    Summable (weight r H m v) ∧
    (∑' p, weight r H m v p) ≤
      ((1-r)⁻¹ * (√(∑' s, m s) * √(∑' t, v t))) / r^H := by
  have nn : 0 ≤ weight r H m v := by
    intro p
    change 0 ≤ weight r H m v p
    unfold weight
    split <;> positivity
  exact ⟨summable_of_sum_le nn (finite H mp vp ms vs rp rs),
    Real.tsum_le_of_sum_le nn (finite H mp vp ms vs rp rs)⟩

end FlagRecovery.Level
