module
public import TriplePrice.NilpotentPivot
public import TriplePrice.ChannelMoments

@[expose] public section
noncomputable section
namespace TriplePrice.Charged
open Finset
variable {K I : Type*} [Field K] {p : ℕ}


open Residue

variable [CharZero K]

theorem inverse_constant {n : ℕ} (hn : n ≠ 0) :
    Ring.inverse (n : I → K) = (n : I → K)⁻¹ := by
  have he : (n : I → K)*(n : I → K)⁻¹ = 1 := by
    funext i
    simp only [Pi.mul_apply,Pi.inv_apply,Pi.natCast_apply,Pi.one_apply]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)
  have hu := IsUnit.of_mul_eq_one _ he
  exact hu.mul_left_cancel ((Ring.mul_inverse_cancel _ hu).trans he.symm)

omit [CharZero K] in
theorem coefficient_zero : coefficient (I → K) 0 = 1 := by
  simp [coefficient]

theorem coefficient_next (n : ℕ) :
    coefficient (I → K) (n+1) = coefficient (I → K) n * (↑(n+1) : I → K)⁻¹ := by
  unfold coefficient
  rw [inverse_constant (Nat.factorial_ne_zero _), inverse_constant (Nat.factorial_ne_zero _)]
  funext i
  simp only [Pi.mul_apply,Pi.inv_apply,Pi.natCast_apply,Nat.factorial_succ,Nat.cast_mul,mul_inv_rev]

theorem falling_binomial (X : I → Fin p) (j : ℕ) :
    bin (K := K) X j = fall X j * coefficient (I → K) j := by
  induction j with
  | zero => funext i; simp [coefficient_zero,fall_zero,bin]
  | succ j ih =>
    rw [bin_next,ih,fall_step,coefficient_next]
    ring

theorem digit_series (θ : I → K) (X : I → Fin p) :
    charPow θ X =
      ∑ j ∈ range p, (θ-1)^j * (fall X j * coefficient (I → K) j) := by
  funext i
  rw [Finset.sum_apply,charPow]
  have he : θ i ^ (X i).val =
      ∑ j ∈ range ((X i).val+1), (θ i-1)^j * ((X i).val.choose j : K) := by
    simpa using add_pow (θ i-1) 1 (X i).val
  simp only [← falling_binomial,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.one_apply,bin]
  rw [he]
  apply sum_subset (range_mono (X i).isLt)
  intro j _ hj
  simp only [mem_range] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

variable (H : Level (I → K))

theorem coefficient_cost (hu : smallUnits H p) (i : ℕ) (hi : i < p) :
    H.ok (coefficient (I → K) i) 0 := by
  induction i with
  | zero => rw [coefficient_zero];exact H.one
  | succ i ih =>
    rw [coefficient_next]
    exact H.product (ih (by omega)) (hu _ (by omega) hi)

omit [CharZero K] in
theorem falling_error (X : I → Fin p) {r : ℝ} (hr : 0 ≤ r)
    (hx : H.ok (digit X) (-r)) (i : ℕ) :
    H.ok (fall X i - digit X ^ i) (-(i*r)+r) := by
  have h : ∀ j ∈ range i, H.ok ((digit X-(j : I → K)) - digit X) (-r+r) := by
    intro j _
    simp only [sub_right_comm (digit X) (j : I → K),sub_self,zero_sub,neg_add_cancel]
    exact H.neg (H.natural _)
  have hh := H.mixed_product (x := fun _ => digit X) (h := fun _ => -r)
    hr (fun _ _ => hx) h
  simpa only [fall,prod_const,card_range,sum_const,nsmul_eq_mul,mul_neg] using hh

end TriplePrice.Charged
