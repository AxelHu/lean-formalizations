module
public import TriplePrice.CyclicNewton

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]


variable (H : Level R) {B C w : ℝ} {z W : R} {g k : ℕ}

/-- The stated input on b is just the valuation bound on the inverse
cyclotomic differences. The centre k need not be zero. -/
theorem divided_gain (hg : Odd g) (hk : k < g)
    (b : ℕ → R) (hi : ∀ i, 0 < i → i < g → (1-z^i)*b i = 1 ∧ H.ok (b i) (-C))
    (hz : H.ok z 0) (he : H.ok (z^g-1) B) (hc : 0 ≤ C) (h : 2*C ≤ B)
    (hw : C ≤ w) (hy : H.ok W w) :
    H.ok (divided z g b (z^k*(1+W)) - W) (w+gain B C w) := by
  let G := fun i : ℕ => 1+W*b (i+1)
  let D := fun i : ℕ => step z W g k b (i+1)
  let t := range (g-1)
  have hs : 0 ≤ gain B C w := gain_nonneg hc h hw
  have hk₀ := H.power_zero hz k
  have hG (i) (hit : i ∈ t) : H.ok (z^k * G i) 0 := by
    have hi' := mem_range.mp hit
    exact H.product hk₀ (H.add H.one (H.times hy (hi (i+1) (by omega) (by omega)).2 (by linarith)))
  have hd : H.ok ((∏ i ∈ t, D i) - ∏ i ∈ t, z^k * G i) (gain B C w) := by
    refine H.prod_diff hs (fun i hit => ?_) hG
    have hi' := mem_range.mp hit
    exact H.mono (step_cost H hk (by omega : i+1 < g) hz he b
      (hi (i+1) (by omega) (by omega))) (min_le_left ..)
  have heq : z^k * (∏ i ∈ t, z^k * G i) = (z^g)^k * ∏ i ∈ t, G i := by
    rw [prod_mul_distrib, prod_const, ← mul_assoc, ← pow_succ', show t.card + 1 = g by
      unfold t; rw [card_range]; omega, ← pow_mul, Nat.mul_comm, pow_mul]
  have hm : H.ok (z^k*(∏ i ∈ t, z^k * G i)-1) (gain B C w) := by
    rw [heq]
    exact H.near_one hs (H.near_pow hs (H.mono he (min_le_of_left_le (by linarith))) k)
      (paired_product H hg b hi he hc h hw hy)
  have ht : H.ok (z^k*(∏ i ∈ t, D i)-1) (gain B C w) := by
    have hh := H.times hk₀ hd (show gain B C w ≤ 0 + gain B C w by simp)
    rw [mul_sub] at hh
    simpa only [sub_add_sub_cancel] using H.add hh hm
  rw [divided_eq z W hk, ← mul_sub_one]
  exact H.mul hy ht

end TriplePrice.Charged
