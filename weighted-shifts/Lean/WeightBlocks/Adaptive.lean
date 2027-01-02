module
public import WeightBlocks.Sampling
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Pay once for the selected subset, even with sample-dependent reserve sizes
Information in this module uses natural logarithms.
-/

@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Finset Real

variable {C F : Type*} [Fintype C] [Fintype F] [DecidableEq C]
variable {p a : F → ℝ}

def mass (p : F → ℝ) (x : C → F) := ∏ i, p (x i)

theorem fixed_subset {U : Finset C} {v : C → F → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hv : ∀ i ∈ U, ∀ x, 0 ≤ v i x)
    (ht : ∀ i ∈ U, ∑ x, p x * (exp (a x) * v i x) ≤ 1) :
    ∑ x : C → F, mass p x *
      (exp (∑ i ∈ U, a (x i)) * ∏ i ∈ U, v i (x i)) ≤ 1 := by
  let L (i : C) (x : F) := p x * (if i ∈ U then exp (a x) * v i x else 1)
  have hL i : 0 ≤ ∑ x, L i x := by
    refine sum_nonneg fun x _ => mul_nonneg (hp x) ?_
    split
    · exact mul_nonneg (exp_pos _).le (hv i ‹_› x)
    · exact zero_le_one
  have hU i : ∑ x, L i x ≤ 1 := by
    by_cases hi : i ∈ U
    · simpa only [L,ite_eq_left hi] using ht i hi
    · simp only [L,ite_eq_right hi,mul_one,hp₁,le_refl]
  have hb := prod_le_one₀ (s:=univ) (fun i _ => hL i) (fun i _ => hU i)
  rw [Fintype.prod_sum] at hb
  refine le_trans (le_of_eq ?_) hb
  refine sum_congr rfl fun x _ => ?_
  unfold L mass
  rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_mul_distrib, Real.exp_sum]

theorem one_fibre {T g : ℝ} {Ω : Finset (C → F)} {U : Finset C}
    {v : C → F → ℝ} {d : (C → F) → ℕ}
    (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hv : ∀ i ∈ U, ∀ x, 0 ≤ v i x)
    (ht : ∀ i ∈ U, ∑ x, p x * (exp (a x) * v i x) ≤ 1)
    (hr : ∀ x ∈ Ω, T ≤ (∑ i ∈ U, a (x i)) + d x * g) :
    ∑ x ∈ Ω, mass p x * (exp (-(d x:ℝ)*g) * ∏ i ∈ U, v i (x i)) ≤ exp (-T) := by
  let cost (x : C → F) := mass p x *
    (exp (∑ i ∈ U, a (x i)) * ∏ i ∈ U, v i (x i))
  have hm (x : C → F) : 0 ≤ mass p x := prod_nonneg fun i _ => hp (x i)
  have hx (x : C → F) : 0 ≤ ∏ i ∈ U, v i (x i) :=
    prod_nonneg fun i hi => hv i hi _
  have ho : (∑ x ∈ Ω, cost x) ≤ 1 := by
    apply le_trans _ (fixed_subset hp hp₁ hv ht)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ Ω) fun x _ _ =>
      mul_nonneg (hm x) (mul_nonneg (exp_pos _).le (hx x))
  have hb := mul_le_mul_of_nonneg_left ho (exp_pos (-T)).le
  rw [mul_one, mul_sum] at hb
  refine le_trans (sum_le_sum fun x h => ?_) hb
  have he := exp_le_exp.mpr (show -(d x:ℝ)*g ≤ -T + ∑ i ∈ U, a (x i) by
    linarith only [hr x h])
  rw [exp_add] at he
  unfold cost
  rw [mul_left_comm (exp (-T)), ← mul_assoc (exp (-T))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (hx x)) (hm x)

theorem adaptive_payment {T g : ℝ} {Ω : Finset (C → F)}
    {V : Finset C → C → F → ℝ} {d : (C → F) → ℕ}
    {U : (C → F) → Finset C} {choices : Finset (Finset C)}
    (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hv : ∀ s ∈ choices, ∀ i ∈ s, ∀ x, 0 ≤ V s i x)
    (ht : ∀ s ∈ choices, ∀ i ∈ s, ∑ x, p x * (exp (a x) * V s i x) ≤ 1)
    (hu : ∀ x ∈ Ω, U x ∈ choices)
    (hr : ∀ x ∈ Ω, T ≤ (∑ i ∈ U x, a (x i)) + d x * g) :
    ∑ x ∈ Ω, mass p x *
        (exp (-(d x:ℝ)*g) * ∏ i ∈ U x, V (U x) i (x i))
        ≤ choices.card * exp (-T) := by
  rw [← sum_fiberwise_of_maps_to hu]
  refine le_trans (sum_le_sum (g:=fun _ => exp (-T)) ?_) ?_
  · intro s hs
    have hh : ∀ x ∈ Ω.filter (fun x => U x = s),
        T ≤ (∑ i ∈ s, a (x i)) + d x * g := by
      intro x h
      rw [← (mem_filter.mp h).2]
      exact hr x (mem_filter.mp h).1
    apply le_trans _ (one_fibre hp hp₁ (hv s hs) (ht s hs) hh)
    exact le_of_eq (sum_congr rfl fun x h => by rw [(mem_filter.mp h).2])
  · simp only [sum_const, nsmul_eq_mul, le_refl]

end
end WeightBlocks.Pool
