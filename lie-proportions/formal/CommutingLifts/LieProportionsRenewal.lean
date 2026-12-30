module
public import CommutingLifts.LieProportionsRadius

/-!
# Uniform estimates for the series after elimination of the divisible degrees
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Radius

def rejected (m p k : ℕ) : ℝ :=
  if p ∣ k+1 then block m k else 0

def allowed (m p k : ℕ) : ℝ :=
  if p ∣ k+1 then 0 else block m k

theorem rej_nn (m p k : ℕ) : 0 ≤ rejected m p k := by
  unfold rejected
  split
  · exact block_nn _ _
  · exact le_rfl

theorem allow_nn (m p k : ℕ) : 0 ≤ allowed m p k := by
  unfold allowed
  split
  · exact le_rfl
  · exact block_nn _ _

theorem split_bound (m p N : ℕ) :
    ∑ k ∈ range N, allowed m p k + ∑ k ∈ range N, rejected m p k ≤ 25/24 := by
  rw [← sum_add_distrib]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (block_bound m (range N))
  intro i _
  by_cases h : p ∣ i+1 <;> simp [allowed, rejected, h]

theorem rej_bound (m p N : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ range N, rejected m p k ≤ 19/24 := by
  obtain ⟨k, _, _, hk, hl, _⟩ := distinguished m p hp
  have hle := single_le_sum (s := range (N+k+1)) (f := allowed m p)
    (fun i _ => allow_nn _ _ _) (mem_range.mpr (by omega : k < N+k+1))
  rw [allowed, ite_eq_right hk] at hle
  have hsub : range N ⊆ range (N+k+1) := range_mono (by omega)
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => rej_nn m p i)) ?_
  linarith [split_bound m p (N+k+1)]

def letter (m p k : ℕ) : ℝ :=
  allowed m p k + ∑ j ∈ range k, if _h : j < k then
    rejected m p j * letter m p (k-1-j) else 0
termination_by k
decreasing_by omega

theorem renewal (m p k : ℕ) :
    letter m p k =
      allowed m p k + ∑ j ∈ range k, rejected m p j * letter m p (k-1-j) := by
  rw [letter]
  exact congrArg (_ + ·) (sum_congr rfl fun _ hj => dite_eq_left (mem_range.mp hj))

theorem letter_nn (m p k : ℕ) : 0 ≤ letter m p k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [renewal]
    refine add_nonneg (allow_nn _ _ _) (sum_nonneg fun j hj => ?_)
    have hj' := mem_range.mp hj
    exact mul_nonneg (rej_nn _ _ _) (ih _ (by omega))

theorem letter_zero (m p : ℕ) : letter m p 0 = 0 := by
  rw [renewal]
  simp [allowed, block_zero]

theorem letter_small (m p k : ℕ) (hk : k ≤ 2) : letter m p k = allowed m p k := by
  rw [renewal]
  suffices ∑ j ∈ range k, rejected m p j * letter m p (k-1-j) = 0 by rw [this, add_zero]
  apply sum_eq_zero
  intro j hj
  have hj' := mem_range.mp hj
  by_cases hz : j = 0
  · simp [hz, rejected, block_zero]
  · simp [show k-1-j = 0 by omega, letter_zero]

theorem convolution {u v : ℕ → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (N : ℕ) :
    (∑ k ∈ range N, ∑ j ∈ range k, u j * v (k-1-j)) ≤
      (∑ i ∈ range N, u i) * ∑ j ∈ range N, v j := by
  rw [sum_sigma', sum_mul_sum, ← sum_product (f := fun x : ℕ × ℕ => u x.1 * v x.2)]
  apply sum_le_sum_of_injOn (fun x => (x.2, x.1-1-x.2))
  · rintro ⟨k,i⟩ hk ⟨l,j⟩ hl heq
    simp only [mem_coe, mem_sigma, mem_range, Prod.mk.injEq] at hk hl heq
    obtain ⟨rfl⟩ := heq.1
    have : k = l := by omega
    subst l
    rfl
  · intro y hy
    obtain ⟨⟨k,j⟩, h, rfl⟩ := mem_image.mp hy
    simp only [mem_sigma, mem_range, mem_product] at h ⊢
    omega
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => mul_nonneg (hu _) (hv _)

theorem letter_bound (m p N : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ range N, letter m p k ≤ 6/5 := by
  have c := convolution (rej_nn m p) (letter_nn m p) N
  have e : ∑ k ∈ range N, letter m p k =
      (∑ k ∈ range N, allowed m p k) +
      ∑ k ∈ range N, ∑ j ∈ range k, rejected m p j * letter m p (k-1-j) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun k _ => renewal m p k)
  by_contra! h
  have hh := mul_lt_mul_of_pos_left h
    (by linarith [rej_bound m p N hp] : 0 < 1 - ∑ i ∈ range N, rejected m p i)
  linarith [split_bound m p N, rej_bound m p N hp]

theorem concentration {ι : Type*} {s : Finset ι} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i ∈ s, a i ≤ 6/5)
    {j : ι} (hj : j ∈ s) (hlo : 1/4 ≤ a j) (hhi : a j ≤ 3/5) :
    (∑ i ∈ s, a i ^ 2) ≤ 193/200 ∧ (∀ i ∈ s, a i ≤ 19/20) := by
  have e := sum_erase_add s a hj
  have hnn := sum_nonneg (s := s.erase j) (f := a) (fun i _ => ha i)
  have hs' : (∑ i ∈ s.erase j, a i) ^ 2 ≤ (6/5 - a j) ^ 2 := by
    exact pow_le_pow_left₀ hnn (by linarith) _
  constructor
  · rw [← sum_erase_add s (fun i => a i ^ 2) hj]
    have hsq := sum_sq_le_sq_sum_of_nonneg (s := s.erase j) (f := a) (fun i _ => ha i)
    nlinarith [mul_nonneg (show 0 ≤ a j - 1/4 by linarith)
      (show 0 ≤ 19/20 - a j by linarith)]
  · intro i hi
    by_cases h : i = j
    · subst i
      linarith
    · have := single_le_sum (f := a) (fun l _ => ha l) (mem_erase.mpr ⟨h, hi⟩)
      linarith

theorem square_bound (m p N : ℕ) (hp : 2 ≤ p) :
    (∑ i ∈ range N, letter m p i ^ 2) ≤ 193/200 ∧ (∀ i ∈ range N, letter m p i ≤ 19/20) := by
  obtain ⟨k, _, hk, hnd, hl, hu⟩ := distinguished m p hp
  have he : letter m p k = block m k := by
    rw [letter_small m p k hk, allowed, ite_eq_right hnd]
  rw [← he] at hl hu
  have hc := concentration (letter_nn m p) (letter_bound m p (N+3) hp)
    (mem_range.mpr (by omega : k < N+3)) hl hu
  have hsub : range N ⊆ range (N+3) := range_mono (by omega)
  exact ⟨(sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans hc.1,
    fun i hi => hc.2 i (hsub hi)⟩

end Radius

end LieProportions

end
end CommutingLifts
