import FWSwing
import FWReplace
import FWCentral

noncomputable section
open Polynomial
namespace FiniteWhitney

/-- The observation price U for a value list. Satisfied sites in Z
are unavailable, whereas accumulation points permit repetitions.
No distinctness condition is needed in the comparison itself. -/
def ValuePrice (S : Multiset ℝ) (E Z : Set ℝ) (b : ℕ) (U : ℝ) : Prop :=
  ∀ y ∈ E, (y ∈ Z → y ∉ S) → ∀ D W : Multiset ℝ,
    D + W = S → D.card ≤ b → allDist y W ≤ U

variable {b L : ℕ} {a u U : ℝ} {T R X : Multiset ℝ} {E Z : Set ℝ}

theorem far_price (hl : 0 < L) (hb : ValuePrice (T+R) E Z b U)
    {y : ℝ} (hy : y ∈ E) (hd : ∀ z ∈ T, |z-a| ≤ u) (hfar : 2*u < |y-a|)
    (hocc : y ∈ Z → (Multiset.replicate T.card a + L • R).count y < L)
    {D W : Multiset ℝ} (he : D+W = Multiset.replicate T.card a + L • R)
    (hs : D.card ≤ b) (hunit : ∀ z ∈ W, |y-z| ≤ 1) :
    allDist y W ≤ 2^T.card * U := by
  have hh : y ∈ Z → y ∉ T+R := by
    intro hz hm
    rcases Multiset.mem_add.mp hm with ht | hr
    · linarith [hd y ht,abs_nonneg (y-a)]
    have hv := hocc hz
    rw [Multiset.count_add, Multiset.count_nsmul] at hv
    have hp := Multiset.count_pos.mpr hr
    have hg : L ≤ L * R.count y := Nat.le_mul_of_pos_right _ hp
    omega
  have ho : Multiset.replicate T.card a + R ≤ D + W := by
    rw [he]
    refine Multiset.le_iff_count.mpr fun z => ?_
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_nsmul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hl) _
  have hcomp (z) (hz : z ∈ T) : |y-a| ≤ 2*|y-z| := by
    have hx := abs_add_le (y-z) (z-a)
    rw [sub_add_sub_cancel] at hx
    linarith [hd z hz]
  obtain ⟨D',W',he',hc,hp⟩ := reduce_extra ho hunit
  obtain ⟨B,V,hv,hc',hp'⟩ := uncenter hcomp he'
  exact hp.trans (hp'.trans (mul_le_mul_of_nonneg_left (hb y hy hh B V hv
    (by omega)) (by positivity)))

/-- A common upper bound for every low-order demand in the full
multiplicity-L norm. The near sites are moved to a, all remaining
root occurrences are taken L times. -/
theorem probe_price (hl : 0 < L) (hu : 0 ≤ u) (hu' : 2*u ≤ 1) (hU : 0 ≤ U)
    (hb : ValuePrice (T+R) E Z b U) (hn : b < T.card)
    (hd : ∀ z ∈ T, |z-a| ≤ u) (hf : ∀ z ∈ R, 2*u ≤ |a-z|)
    (hx : ∀ y ∈ X, y ∈ E) (hm : ∀ y ∈ Z, X.count y ≤ L)
    (hk : X.card ≤ b+1)
    (hdiam : ∀ y ∈ E, ∀ z ∈ Multiset.replicate T.card a + L • R, |y-z| ≤ 1) :
    DeletedBound (Multiset.replicate T.card a + L • R) X
      (2^T.card * U + 2^(T.card + L*R.card) * (2*u * allDist a R ^ L)) := by
  intro D W he hs y hy
  have hy' := hx y (Multiset.count_pos.mp (Nat.zero_lt_of_lt hy))
  have hc : D.card ≤ b := by omega
  by_cases h : |y-a| ≤ 2*u
  · have hfr (z) (hz : z ∈ L • R) : 2*u ≤ |a-z| := by
      have hzr := Multiset.count_pos.mpr hz
      rw [Multiset.count_nsmul] at hzr
      exact hf z (Multiset.count_pos.mp (Nat.pos_of_mul_pos_left hzr))
    have hp := central_price h hu' hfr he (hc.trans_lt hn)
    rw [Multiset.card_nsmul,allDist_nsmul] at hp
    exact hp.trans (le_add_of_nonneg_left (by positivity))
  · have hunit (z) (hz : z ∈ W) : |y-z| ≤ 1 :=
      hdiam y hy' z (he ▸ (Multiset.mem_add.mpr (Or.inr hz) : z ∈ D+W))
    have hp := far_price hl hb hy' hd (lt_of_not_ge h) (fun hz => hy.trans_le (hm y hz))
      he hc hunit
    have hnn := allDist_nonneg a R
    exact hp.trans (le_add_of_nonneg_right (by positivity))


/-- Both estimates are for the same polynomial. The low observation
may use an arbitrary list of at most b+1 nodes. Only the low list
has the isolated-site multiplicity budget L. -/
theorem probe_estimates {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hl : 0 < L) (hu : 0 ≤ u) (hu' : 2*u ≤ 1) (hur : 2*u ≤ r) (ht : u ≤ θ*r)
    (hU : 0 ≤ U) (hb : ValuePrice (T+R) E Z b U) (hn : b < T.card)
    (hd : ∀ z ∈ T, |z-a| ≤ u) (hf : ∀ z ∈ R, r ≤ |a-z|)
    (hs : (((T.card + L*R.card).choose T.card : ℝ) - 1) * 2^(L*R.card) * θ ≤ 1/2)
    (hx : ∀ y ∈ X, y ∈ E) (hm : ∀ y ∈ Z, X.count y ≤ L)
    (hk : X.card ≤ b+1)
    (hdiam : ∀ y ∈ E, ∀ z ∈ Multiset.replicate T.card a + L • R, |y-z| ≤ 1) :
    let S := Multiset.replicate T.card a + L • R
    allDist a R ^ L / 2 ≤ |divided (a ::ₘ T) (rootPoly S)| ∧
    |divided X (rootPoly S)| ≤
      (S.card.choose (X.card-1) : ℝ) *
        (2^T.card * U + 2^(T.card + L*R.card) * (2*u * allDist a R ^ L)) := by
  have hfr (z) (hz : z ∈ L • R) : r ≤ |a-z| := by
    have hp := Multiset.count_pos.mpr hz
    rw [Multiset.count_nsmul] at hp
    exact hf z (Multiset.count_pos.mp (Nat.pos_of_mul_pos_left hp))
  have hlo := concentrated_lower (a := a) (T := T) hr hθ hθ' hfr
    (fun z hz => (hd z hz).trans ht) (by rwa [Multiset.card_nsmul])
  rw [allDist_nsmul] at hlo
  have hhi := probe_price hl hu hu' hU hb hn hd (fun z hz => hur.trans (hf z hz))
    hx hm hk hdiam
  have hnn := allDist_nonneg a R
  exact ⟨hlo, divided_upper _ _ (by positivity) hhi⟩


end FiniteWhitney
