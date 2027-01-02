module
public import TriplePrice.DigitBands
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
namespace TriplePrice.Charged.Bands
open Finset

variable {p e f i j : ℕ} {β x y t a b c d : ℝ}

/-- Amount assigned by clipping the common price parameter at each digit. -/
def amount (p e : ℕ) (t : ℝ) :=
  ∑ i ∈ range e, fill p e i (t-base p e i)

theorem amount_continuous (p e : ℕ) : Continuous (amount p e) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_const.min (continuous_id.sub continuous_const)).sub
    (continuous_const.min (continuous_id.sub continuous_const))

theorem amount_nonneg (hp : 2 ≤ p) (e : ℕ) (t : ℝ) : 0 ≤ amount p e t :=
  sum_nonneg fun i _ => fill_nonneg hp e i _

theorem amount_le (hp : 2 ≤ p) (he : 0 < e) (t : ℝ) : amount p e t ≤ A p := by
  let u := cap p e
  calc
    _ ≤ ∑ i ∈ range e, (u i-u (i+1)) := sum_le_sum fun i _ => fill_le hp e i _
    _ = _ := by rw [sum_range_sub']; simp [u,cap,he]

theorem amount_zero (hp : 2 ≤ p) (e : ℕ) (h : t ≤ 0) : amount p e t = 0 :=
  sum_eq_zero fun i _ => fill_bot hp (by linarith [cap_nonneg hp e (i+1),base_nonneg hp e i])

theorem upper_clip (hp : 2 ≤ p) (he : 0 < e) (i : ℕ) (t : ℝ) :
    amount p e t ≤ max (cap p e (i+1)) (t-base p e i) := by
  let u := max (cap p e (i+1)) (t-base p e i)
  have hu : cap p e (i+1) ≤ u := le_max_left ..
  have heq := sum_fill p he ((cap_nonneg hp ..).trans hu)
  apply le_trans _ (heq.le.trans (min_le_right ..))
  apply sum_le_sum
  intro j _
  rcases le_or_gt j i with h|h
  · exact fill_mono hp _ _ ((sub_le_sub le_rfl (base_anti hp e h)).trans (le_max_right ..))
  rw [fill_top hp ((cap_anti hp e h).trans hu)]
  exact fill_le hp e j _

theorem lower_clip (hp : 2 ≤ p) (he : 0 < e) (i : ℕ) (t : ℝ) :
    min (cap p e i) (t-base p e i) ≤ amount p e t := by
  let u := min (cap p e i) (t-base p e i)
  have hu : u ≤ cap p e i := min_le_left ..
  rcases le_total u 0 with h|h
  · exact h.trans (amount_nonneg hp ..)
  have ht : u ≤ A p := hu.trans ((cap_anti hp e (Nat.zero_le i)).trans (cap_zero p he).le)
  have heq := sum_fill p he h
  rw [min_eq_right ht] at heq
  apply heq.ge.trans
  apply sum_le_sum
  intro j _
  rcases le_or_gt i j with h'|h'
  · exact fill_mono hp _ _ ((min_le_right ..).trans (sub_le_sub le_rfl (base_anti hp e h')))
  rw [fill_bot hp (hu.trans (cap_anti hp e h'))]
  exact fill_nonneg hp e j _

/-- Independent clipping gives the ordered digit schedule itself. -/
theorem clipped (hp : 2 ≤ p) (he : 0 < e) (i : ℕ) (t : ℝ) :
    fill p e i (amount p e t) = fill p e i (t-base p e i) := by
  apply le_antisymm
  · apply (fill_mono hp e i (upper_clip hp he i t)).trans
    rcases le_total (t-base p e i) (cap p e (i+1)) with h|h
    · rw [max_eq_left h,fill_bot hp le_rfl]
      exact fill_nonneg hp e i _
    rw [max_eq_right h]
  apply le_trans _ (fill_mono hp e i (lower_clip hp he i t))
  rcases le_total (cap p e i) (t-base p e i) with h|h
  · rw [min_eq_left h,fill_top hp le_rfl]
    exact fill_le hp e i _
  rw [min_eq_right h]

theorem amount_full (hp : 2 ≤ p) (he : 0 < e) (ht : A p + base p e 0 ≤ t) :
    amount p e t = A p := by
  have h := lower_clip hp he 0 t
  rw [cap_zero p he,min_eq_left (by linarith : A p ≤ t-base p e 0)] at h
  exact (amount_le hp he t).antisymm h

end TriplePrice.Charged.Bands
