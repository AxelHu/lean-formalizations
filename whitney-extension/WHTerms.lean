import WHMatch
import WHTranslate

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight
variable (w : Weight)

/-- The contribution of the translated k-th jet bound at radius r.
    Here x = 7 d h / H and s = H r in the application. -/
def term (s x : ℝ) (k : ℕ) : ℝ := w.L k * mon (x*s) k

lemma term_bound {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) {k : ℕ}
    (hn : w.order s ≤ k) (hr : 0 < k → s ≤ 11*w.R (k-1)) :
    w.term s x k ≤ w.Z s * (11 * Real.exp 1 * x)^k := by
  rcases k.eq_zero_or_pos with hk|hk
  · have ho : w.order s = 0 := by omega
    have he : w.Z s = 1 := by
      unfold Z
      rw [ho]
      simp [least]
    simpa [hk, he, term, mon] using w.L_le_M 0
  rw [term, mon, ← mul_div_assoc, mul_comm (w.Z s)]
  exact w.matching_term hs hx hk hn (hr hk)

lemma peak {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    w.term s x (w.order s) ≤ w.Z s * (11 * Real.exp 1 * x)^w.order s := by
  apply w.term_bound hs hx le_rfl
  exact w.eligible hs (by linarith) (h := le_rfl)

lemma high_degrees {s a x : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (hsmall : 11 * Real.exp 1 * x ≤ 1/2) (ha : 0 < a) (hsa : s ≤ 11*a)
    {p : ℕ} (hp : p ≤ w.order a) :
    ∑ k ∈ Finset.Ico (w.order s) (p+1), w.term s x k ≤
      2 * w.Z s * (11 * Real.exp 1 * x)^w.order s := by
  apply geom_block (by positivity) hsmall (w.Z_pos hs).le
  intro k hk
  obtain ⟨hn,hp'⟩ := Finset.mem_Ico.mp hk
  exact w.term_bound hs hx hn (fun h => w.eligible ha hsa h ((Nat.le_of_lt_succ hp').trans hp))

/-- The low translated remainder and the two tails. For n = 0 the
    low remainder is absent, so charging the peak also works. -/
theorem common_bound {s a b x : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (hsmall : 11 * Real.exp 1 * x ≤ 1/2)
    (ha : 0 < a) (hsa : s ≤ 11*a) (hb : 0 < b) (hsb : s ≤ 11*b)
    {p q : ℕ} (hp : p ≤ w.order a) (hq : q ≤ w.order b) :
    w.term s x (w.order s) +
      (∑ k ∈ Finset.Ico (w.order s) (p+1), w.term s x k) +
      (∑ k ∈ Finset.Ico (w.order s) (q+1), w.term s x k)
      ≤ 5 * w.Z s * (11 * Real.exp 1 * x)^w.order s := by
  have h1 := w.high_degrees hs hx hsmall ha hsa hp
  have h2 := w.high_degrees hs hx hsmall hb hsb hq
  exact (add_le_add (add_le_add (w.peak hs hx) h1) h2).trans_eq (by ring)

/-- Passing from a coefficient bound to an arbitrary derivative order. -/
theorem read_derivative {r H V A : ℝ} (hr : 0 < r) (hH : 0 < H) (hA : 0 ≤ A)
    (j : ℕ) (hv : V * mon r j ≤ A) :
    V ≤ A * (2*H)^j * w.D (H*r) j := by
  have hf : 0 < (j.factorial:ℝ) := by positivity
  have ht := w.factorial_le (mul_pos hH hr) j
  rw [mon, ← mul_div_assoc, div_le_iff₀ hf] at hv
  apply (mul_le_mul_iff_left₀ (pow_pos hr j)).mp
  exact (hv.trans (mul_le_mul_of_nonneg_left ht hA)).trans_eq (by
    rw [← mul_assoc (2:ℝ) H r, mul_pow]; ring)

end Weight

end MixedWhitney
