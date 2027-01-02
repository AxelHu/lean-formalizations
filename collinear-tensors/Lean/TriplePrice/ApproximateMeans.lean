module
public import TriplePrice.DegreeBlocks
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


variable {A Γ J : Type*} [Fintype A] [AddCommMonoid Γ] [Fintype J]


def mass (z : A → J → ℝ) (μ : J → ℝ) := ∑ j, ∑ a, |z a j - μ j|

theorem mass_nonneg (z : A → J → ℝ) (μ : J → ℝ) : 0 ≤ mass z μ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

def counts (N : ℕ) (ξ : A → ℝ) (a : A) := ⌊(N : ℝ) * ξ a⌋₊ + 1

theorem residual (N : ℕ) {ξ : A → ℝ} (h : ξ ∈ laws A) (a : A) :
    |(counts N ξ a : ℝ) - N * ξ a| ≤ 1 := by
  have hn : 0 ≤ (N : ℝ) * ξ a := mul_nonneg (Nat.cast_nonneg _) (h.1.1 a)
  simp only [counts, Nat.cast_add, Nat.cast_one]
  have hh := Nat.lt_floor_add_one ((N : ℝ) * ξ a)
  rw [abs_of_pos (sub_pos.mpr hh)]
  linarith only [Nat.floor_le hn]

theorem at_least (N : ℕ) {ξ : A → ℝ} (h : ξ ∈ laws A) :
    N ≤ ∑ a, counts N ξ a := by
  have hm : (N : ℝ) ≤ ∑ a, (counts N ξ a : ℝ) := by
    calc
      _ = ∑ a, (N : ℝ) * ξ a := by rw [← mul_sum, h.2, mul_one]
      _ ≤ _ := sum_le_sum fun a _ => by
        simp only [counts, Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one _).le
  exact_mod_cast hm

omit [Fintype J] in
theorem coordinate_error {z : A → J → ℝ} {μ : J → ℝ} {ξ : A → ℝ}
    (h : ξ ∈ fibre z μ) (N : ℕ) (n : ℕ) (hn : 0 < n) (he : ∑ a, counts N ξ a = n)
    (j : J) :
    (n : ℝ) * |center z (empirical n (counts N ξ)) j - μ j| ≤ ∑ a, |z a j - μ j| := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  let m := counts N ξ
  have hm : ∑ a, (m a : ℝ) = n := by rw [← Nat.cast_sum, he]
  have hc : ∑ a, ξ a * z a j = μ j := congrFun h.2 j
  have hz : (n : ℝ) * (center z (empirical n m) j - μ j) =
      ∑ a, ((m a : ℝ) - N * ξ a) * (z a j - μ j) := by
    have ht : (n : ℝ) * center z (empirical n m) j = ∑ a, (m a : ℝ) * z a j := by
      rw [center, mul_sum]
      exact sum_congr rfl fun a _ => by
        rw [empirical, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    rw [mul_sub, ht]
    have ha (a : A) : ((m a : ℝ) - N * ξ a) * (z a j - μ j) =
        (m a : ℝ) * z a j - (m a : ℝ) * μ j - N * (ξ a * z a j) + N * ξ a * μ j := by ring
    have hξ : ∑ a, ξ a = 1 := h.1.2
    simp only [ha, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hm, hc, hξ]
    ring
  rw [← abs_of_pos hp, ← abs_mul, hz]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro a _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (residual N h.1 a)

theorem approximate (γ : A → Γ) (δ : Γ →+ (J → ℝ)) (μ : J → ℝ)
    (h : (fibre (fun a => δ (γ a)) μ).Nonempty) (ε : ℝ) (hε : 0 < ε)
    (L : ℕ) : ∃ b : Block γ, L ≤ b.n ∧ error (average δ b) μ < ε := by
  let z := fun a => δ (γ a)
  obtain ⟨ξ,hξ⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt (max (L : ℝ) (mass z μ / ε))
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hN
  have hl' : L < N := by exact_mod_cast hl
  let n := ∑ a, counts N ξ a
  have hn : N ≤ n := at_least N hξ.1
  have hp : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (hl'.trans_le hn)
  let b : Block γ := from_counts γ _ hp
  refine ⟨b,hl'.le.trans hn,?_⟩
  have hc : center z (empirical n (counts N ξ)) = average δ b :=
    center_total δ b (m := counts N ξ) rfl
  have hs : (n : ℝ) * error (average δ b) μ ≤ mass z μ := by
    rw [← hc, error, mul_sum]
    exact sum_le_sum fun j _ => coordinate_error hξ N n hp rfl j
  have hnr : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hlt := (div_lt_iff₀ hε).mp hu
  exact lt_of_mul_lt_mul_left (hs.trans_lt (hlt.trans_le
    (mul_le_mul_of_nonneg_right hnr hε.le))) (Nat.cast_nonneg _)

theorem approach (γ : A → Γ) (δ : Γ →+ (J → ℝ)) (μ : J → ℝ)
    (h : (fibre (fun a => δ (γ a)) μ).Nonempty) :
    Approaches (fun b : Block γ => error (average δ b) μ) := by
  intro ε hε
  obtain ⟨b,_,hb⟩ := approximate γ δ μ h ε hε 0
  exact ⟨b,hb⟩

end TriplePrice.Mean
