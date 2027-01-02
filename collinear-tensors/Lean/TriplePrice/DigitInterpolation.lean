module
public import TriplePrice.DigitBinomial

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

open Finset
variable {K I : Type*} [Field K] [CharZero K] {p : ℕ}


def atDigit (X : I → Fin p) (j : Fin p) : I → K :=
  ∏ k ∈ univ.erase j, (digit X-(k.val : I → K)) *
    ((j.val : I → K)-(k.val : I → K))⁻¹

theorem atDigit_apply (X : I → Fin p) (j : Fin p) (i : I) :
    atDigit (K := K) X j i = if X i = j then 1 else 0 := by
  rw [atDigit,Finset.prod_apply]
  split_ifs with h
  · apply prod_eq_one
    intro k hk
    have hj : (j.val : K) ≠ k.val := by
      exact_mod_cast (show j.val ≠ k.val from fun e => (mem_erase.mp hk).1 (Fin.ext e.symm))
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.inv_apply,Pi.natCast_apply,digit,h]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr hj)
  · refine prod_eq_zero (mem_erase.mpr ⟨h,mem_univ _⟩) ?_
    simp [digit]

variable (H : Level (I → K))

omit [CharZero K] in
theorem difference_unit (hu : smallUnits H p) (j k : Fin p) (hd : j ≠ k) :
    H.ok ((j.val : I → K)-(k.val : I → K))⁻¹ 0 := by
  have h : j.val ≠ k.val := fun e => hd (Fin.ext e)
  rcases lt_or_gt_of_ne h with h'|h'
  · rw [← neg_sub,← Nat.cast_sub h'.le]
    have he : (-(↑(k.val-j.val) : I → K))⁻¹ = -((↑(k.val-j.val) : I → K)⁻¹) := by
      funext i
      simp
    rw [he]
    exact H.neg (hu _ (by omega) (by omega))
  · rw [← Nat.cast_sub h'.le]
    exact hu _ (by omega) (by omega)

omit [CharZero K] in
theorem atDigit_cost (hu : smallUnits H p) (X : I → Fin p) {u : ℝ}
    (hu₀ : 0 ≤ u) (hx : H.ok (digit X) (-u)) (j : Fin p) :
    H.ok (atDigit X j) (-(((p-1:ℕ):ℝ)*u)) := by
  have hc : (univ.erase j).card = p-1 := by rw [card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin]
  have ht : -(((p-1:ℕ):ℝ)*u) = ∑ _k ∈ univ.erase j, -u := by
    rw [sum_const,hc,nsmul_eq_mul,mul_neg]
  rw [ht]
  unfold atDigit
  apply H.prod
  intro k hk
  exact H.times (H.sub hx (H.mono (H.natural k.val) (by linarith)))
    (difference_unit H hu j k (mem_erase.mp hk).1.symm) (by simp)

/-- Interpolate on the actual digit. The functions indexed by j may still
depend on all other variables, and no independence is needed. -/
theorem interpolate (hu : smallUnits H p) (X : I → Fin p) {u a : ℝ}
    (hu₀ : 0 ≤ u) (hx : H.ok (digit X) (-u))
    (f : Fin p → I → K) (hf : ∀ j, H.ok (f j) a) :
    H.ok (fun i => f (X i) i) (a-((p-1:ℕ):ℝ)*u) := by
  have he : (fun i => f (X i) i) = ∑ j, f j * atDigit X j := by
    funext i
    rw [Finset.sum_apply,sum_eq_single_of_mem (X i) (mem_univ _)]
    · simp [atDigit_apply]
    intro j _ hj
    simp [atDigit_apply,Ne.symm hj]
  rw [he]
  exact H.sum fun j _ => H.mul (hf j) (atDigit_cost H hu X hu₀ hx j)

end TriplePrice.Charged
