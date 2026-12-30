module
public import CommutingLifts.LieProportionsCatalan

/-!
# From the sparse two-index recurrence to the Catalan estimate
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Near

/-- The contribution of a fixed positive-degree generator, up to a cutoff. -/
theorem shift_bound {N a : ℕ} {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 ≤ t)
    {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ range N, ρ^i * (if a ≤ i then t * g (i-a) else 0)) ≤
      ρ^a * t * total ρ N g := by
  simp only [mul_ite, mul_zero, ← sum_filter, total, mul_sum]
  apply sum_le_sum_of_injOn (fun i => i-a)
  · intro i hi j hj hij
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    dsimp at hij
    omega
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp (mem_filter.mp hj).1))
  · intro i hi
    have he : ρ^a * ρ^(i-a) = ρ^i := by
      rw [← pow_add, Nat.add_sub_of_le (mem_filter.mp hi).2]
    apply le_of_eq
    calc
      _ = (ρ^a * ρ^(i-a)) * (t * g (i-a)) := by rw [he]
      _ = _ := by ring
  · intro i _ _
    exact mul_nonneg (mul_nonneg (pow_nonneg hρ _) ht) (mul_nonneg (pow_nonneg hρ _) (hg i))

/-- One convolution in the tail degrees. The first factor is supported on p-powers. -/
theorem sparse_product {ρ : ℝ} {p d : ℕ} (hp : 2 ≤ p) (h₀ : 0 ≤ ρ)
    (h₁ : ρ ≤ 1) (hd : ρ ^ (2^d : ℕ) ≤ 1/2) (M N : ℕ)
    {g f : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ range N, ρ^i * ∑ a ∈ range M, if p^a ≤ i then
          (∑ j ∈ range N with j < p^a, g j) * f (i-p^a) else 0) ≤
      (d+1) * total ρ N g * total ρ N f := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (v_bound hp h₀ h₁ hd M N hg)
    (total_nonneg h₀ hf))
  conv_lhs => enter [2,i]; rw [mul_sum]
  rw [sum_comm, sum_mul]
  exact sum_le_sum fun a _ => shift_bound h₀ (sum_nonneg fun j _ => hg j) hf

/-- Scalar coefficient majorants for the series of symmetric products.
The indices of g are tail degree, then total degree. -/
theorem weighted {ρ : ℝ} {p d : ℕ} (hp : 2 ≤ p) (h₀ : 0 ≤ ρ)
    (h₁ : ρ ≤ 1) (hd : ρ ^ (2^d : ℕ) ≤ 1/2) (M N : ℕ)
    {g : ℕ → ℕ → ℝ} (hg : ∀ b i, 0 ≤ g b i)
    (hb : total ρ N (g 0) ≤ 1)
    (hrec : ∀ s i, i < N → g (s+1) i ≤
      ∑ b : Fin (s+1), ∑ a ∈ range M, if p^a ≤ i then
        (∑ j ∈ range N with j < p^a, g b j) * g (s-b.val) (i-p^a) else 0)
    (s : ℕ) : total ρ N (g s) ≤ (4 * (d+1))^s := by
  apply catalan_majorant (s := fun b => total ρ N (g b)) (by positivity)
    (fun i => total_nonneg h₀ (hg i)) hb _ s
  intro b
  refine le_trans (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hrec b i (mem_range.mp hi)) (pow_nonneg h₀ i)) ?_
  conv_lhs => enter [2,i]; rw [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun t _ => sparse_product hp h₀ h₁ hd M N (hg _) (hg _)

/-- No total-degree loss. Only the scale of q enters, via log₂ q. -/
theorem extreme {p : ℕ} (hp : 2 ≤ p) {q : ℝ} (hq : 1 ≤ q) (M N : ℕ)
    {g : ℕ → ℕ → ℝ} (hg : ∀ b i, 0 ≤ g b i)
    (hb : total (Real.exp (-1/q)) N (g 0) ≤ 1)
    (hrec : ∀ s i, i < N → g (s+1) i ≤
      ∑ b : Fin (s+1), ∑ a ∈ range M, if p^a ≤ i then
        (∑ j ∈ range N with j < p^a, g b j) * g (s-b.val) (i-p^a) else 0)
    (s i : ℕ) :
    total (Real.exp (-1/q)) N (g s) ≤ (4 * (2 + Real.log q / Real.log 2))^s ∧
    Real.exp (-1/q) ^ i * (∑ j ∈ range N with j < i, g s j) ≤
      (4 * (2 + Real.log q / Real.log 2))^s := by
  obtain ⟨d,hd,hd'⟩ := scale hq
  have h₀ := (Real.exp_pos (-1/q)).le
  have h₁ : Real.exp (-1/q) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
  have h := weighted hp h₀ h₁ (scale_exp hq hd) M N hg hb hrec s
  have h' := h.trans (pow_le_pow_left₀ (by positivity)
    (show 4 * ((d:ℝ)+1) ≤ 4 * (2 + Real.log q / Real.log 2) by linarith) s)
  refine ⟨h', le_trans ?_ h'⟩
  rw [mul_sum]
  refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one h₀ h₁ (mem_filter.mp hj).2.le) (hg s j)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun j _ _ => mul_nonneg (pow_nonneg h₀ _) (hg s j))

end Near

end LieProportions

end
end CommutingLifts
