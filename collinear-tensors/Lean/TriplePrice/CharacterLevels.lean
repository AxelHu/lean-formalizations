module
public import TriplePrice.DigitBinomial

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

open Finset
variable {K I : Type*} [Field K] [CharZero K] {p : ℕ}


variable (H : Level (I → K)) {θ : I → K} {u L : ℝ}

theorem bracket_cost (hu : smallUnits H p) (X : I → Fin p)
    (hu₀ : 0 ≤ u) (hx : H.ok (digit X) (-u)) (hθ : H.ok (θ-1) L) (hl : u ≤ L) :
    H.ok (bracket θ X) (-u) := by
  unfold bracket
  apply H.sum
  intro j hj
  rw [mem_range] at hj
  exact H.times (H.power hθ j) (bin_cost H hu X hu₀ hx _ (by omega)) (by
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j)])

theorem bracket_error (hp : 2 ≤ p) (hu : smallUnits H p) (X : I → Fin p)
    (hu₀ : 0 ≤ u) (hx : H.ok (digit X) (-u)) (hθ : H.ok (θ-1) L) (hl : u ≤ L) :
    H.ok (bracket θ X - digit X) (L-2*u) := by
  let f (j : ℕ) := (θ-1)^j * bin X (j+1)
  have hz : f 0 = digit X := by funext i; simp [f,bin,digit]
  have eq : bracket θ X - digit X = ∑ j ∈ (range (p-1)).erase 0, f j := by
    rw [sum_erase_eq_sub (mem_range.mpr (by omega : 0 < p-1)), hz]
    rfl
  rw [eq]
  apply H.sum
  intro j hj
  simp only [mem_erase, mem_range] at hj
  have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
  exact H.times (H.power hθ j) (bin_cost H hu X hu₀ hx _ (by omega)) (by
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hl)])

theorem char_cost (hu : smallUnits H p) (X : I → Fin p)
    (hu₀ : 0 ≤ u) (hx : H.ok (digit X) (-u)) (hθ : H.ok (θ-1) L) (hl : u ≤ L) :
    H.ok (charPow θ X-1) (L-u) := by
  rw [← digit_expansion]
  exact H.mul hθ (bracket_cost H hu X hu₀ hx hθ hl)

def shifted (θ : I → K) (X : I → Fin p) (t : ℕ) :=
  (∑ j ∈ range t, θ^j) + θ^t * bracket θ X

omit [CharZero K] in
theorem shifted_eq (θ : I → K) (X : I → Fin p) (t : ℕ) :
    (θ-1)*shifted θ X t = θ^t*charPow θ X - 1 := by
  rw [shifted, mul_add,mul_geom_sum, mul_left_comm _ (θ^t),digit_expansion]
  ring

theorem shifted_cost (hu : smallUnits H p) (X : I → Fin p) (t : ℕ)
    (hu₀ : 0 ≤ u) (hx : H.ok (digit X) (-u)) (hθ : H.ok (θ-1) L) (hl : u ≤ L) :
    H.ok (shifted θ X t) (-u) := by
  have hθ₀ := H.near (hu₀.trans hl) hθ
  exact H.add (H.sum fun j _ => H.mono (H.power_zero hθ₀ j) (by linarith))
    (H.times (H.power_zero hθ₀ t) (bracket_cost H hu X hu₀ hx hθ hl) (by simp))

theorem shifted_error (hp : 2 ≤ p) (hu : smallUnits H p) (X : I → Fin p) (t : ℕ)
    (hu₀ : 0 ≤ u) (hx : H.ok (digit X) (-u)) (hθ : H.ok (θ-1) L) (hl : u ≤ L) :
    H.ok (shifted θ X t - ((t : I → K)+digit X)) (L-2*u) := by
  have hg : H.ok ((∑ j ∈ range t, θ^j) - (t : I → K)) L := by
    have hh := H.sum (t := range t) (f := fun j => θ^j-1)
      fun j _ => H.near_pow (hu₀.trans hl) hθ j
    simpa only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] using hh
  have h₁ := H.near_pow (hu₀.trans hl) hθ t
  have h₂ := H.times h₁ (bracket_cost H hu X hu₀ hx hθ hl)
    (show L-2*u ≤ L + -u by linarith)
  have h₃ := H.add h₂ (bracket_error H hp hu X hu₀ hx hθ hl)
  rw [sub_mul,one_mul,sub_add_sub_cancel] at h₃
  rw [shifted,add_sub_add_comm]
  exact H.add (H.mono hg (by linarith)) h₃

end TriplePrice.Charged
