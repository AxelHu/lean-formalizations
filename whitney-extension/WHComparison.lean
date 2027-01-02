import WHDescendant

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight
variable (w : Weight)

/-- In arXiv:2010.00103v2, (4.7) and the constant block (4.14)
    obstruct the proposed sufficient inequality for (II) on p.20. -/
theorem block_incompatible {p q r a A u : ℝ}
    (hp : 2 < p) (hpq : p < q) (ha : 1 < a) (hu : 0 < u)
    (hA : 1 ≤ A) (h47 : r-2 < (q-p)*a) :
    (r-q)/(a*u) < (A*q-1)/u := by
  have hq : 0 < q := by linarith
  have hr : r-q < (q-p)*a := by linarith
  have hq' : q-p < A*q-1 := by nlinarith
  rw [mul_comm a, ← div_div, div_right_comm]
  exact div_lt_div_of_pos_right
    (((div_lt_iff₀ (by linarith : 0 < a)).mpr hr).trans hq') hu

/-- A stronger obstruction, using the full tail and (I) at the next
    p-index, without discarding all the blocks beyond it. -/
theorem next_tail_obstruction {p q r : ℕ} {a : ℝ}
    (hp : 2 < p) (hpq : p < q) (hqr : q < r) (ha : 1 < a)
    (h47 : (r:ℝ)-2 < ((q:ℝ)-p)*a)
    (hfirst : w.u q = a * w.u (q-1))
    (hlast : w.u (r-1) = w.u q)
    (hI : w.u (r-1) * w.R (r-1) < r) :
    w.u (q-1) * w.R (q-1) < 2*q := by
  have hp' : (2:ℝ) < p := by exact_mod_cast hp
  have hq' : (3:ℝ) < q := by exact_mod_cast (show 3 < q by omega)
  have hu := w.positive q
  have hi := w.tau_rectangle hqr
  unfold tau at hi
  have hmul := mul_le_mul_of_nonneg_left hi hu.le
  rw [hlast] at hI
  have hr : w.u q * w.R q < 2*(r:ℝ)-q-1 := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hu.ne'] at hmul
    linarith
  have hx : w.u q * w.R q < a * (2*((q:ℝ)-p)) := by linarith
  rw [hfirst, mul_assoc] at hx
  have hy := (mul_lt_mul_iff_right₀ (by linarith : 0 < a)).mp hx
  rw [w.R_decomp (q-1), show q-1+1 = q by omega,
    mul_add, mul_div_cancel₀ _ (w.positive _).ne']
  linarith

/-- Conversion from the inclusive unnormalized descendant to
    the version with first quotient one used in that article. -/
def normalized (k : ℕ) : ℝ := ∏ i ∈ range k, w.tau 0 * ((i:ℝ)+1) / w.tau i

theorem normalize (k : ℕ) : w.normalized k = w.tau 0 ^ k * w.S k := by
  simp only [normalized, S, descQuot, mul_div_assoc, prod_mul_distrib,
    prod_const, card_range]

/-- Both comparisons in one statement with the exact endpoint choices. -/
theorem original_comparison {k : ℕ} (hk : 0 < k) :
    w.normalized k ≤ w.tau 0 ^ k * w.untruncated k ∧
    w.tau 0 ^ k * w.untruncated k ≤ k * (2 * Real.exp 1)^k * w.normalized k := by
  have ht := w.tau_pos 0
  have h := w.endpoint_comparison hk
  rw [normalize]
  constructor
  · exact mul_le_mul_of_nonneg_left ((w.S_le_L k).trans h.1) (by positivity)
  · have hu := h.2.trans (mul_le_mul_of_nonneg_left (w.L_le_S k) (Nat.cast_nonneg k))
    exact (mul_le_mul_of_nonneg_left hu (pow_nonneg ht.le k)).trans_eq (by ring)

end Weight

end MixedWhitney
