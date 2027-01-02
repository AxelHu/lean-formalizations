module
public import TriplePrice.CyclicMoments

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Roots

variable {K : Type*} [Field K] [CharZero K] {w : Profile.Value K}
    {p n r N : ℕ} {z : K}

theorem nonnegative (hp : p.Prime) (hw : w.v p = 1) (hz : IsPrimitiveRoot z (p^(n+1))) :
    0 ≤ w.v (1-z) := by
  rw [distance w hp hw hz]
  exact div_nonneg (levels_pos hp.two_le).1.le (by positivity)

omit [CharZero K] in
theorem weighted_product {u : K} {t : ℝ} {a : ℕ → ℝ}
    (h : ∀ i < N, (scalarLevel w).ok (u-z^i) (a i)) (he : t ≤ ∑ i ∈ range N, a i) :
    (scalarLevel w).ok (newton z N u) t :=
  (scalarLevel w).mono ((scalarLevel w).prod fun i hi => h i (mem_range.mp hi)) he

theorem evaluated (hp : p.Prime) (hw : w.v p = 1) (hz : IsPrimitiveRoot z (p^(n+1)))
    (hN : N < p^(n+1)) (s : ℕ) :
    newton z N (z^N) ≠ 0 ∧
      (scalarLevel w).ok (newton z N (z^s)) (w.v (newton z N (z^N))) := by
  have ht := nonnegative hp hw hz
  let L := levels hp (n+1) ht
  obtain ⟨hn,he⟩ := denominator hp hw hz le_rfl ht hN
  refine ⟨hn,?_⟩
  rw [he,← Moments.mod_power hz.pow_eq_one s]
  have hs := Nat.mod_lt s (pow_pos hp.pos (n+1))
  exact weighted_product (fun i hi => bound hp hw hz le_rfl ht hs (hi.trans hN)) (L.lower N _)

/-- The normalizer for a complete block excluding its single coincident
residue. This version also handles the final digit, of period one. -/
theorem remainder (hp : p.Prime) (hw : w.v p = 1) (hz : IsPrimitiveRoot z (p^(n+1)))
    (hr : r ≤ n+1) (ht : 0 ≤ w.v (1-z)) :
    factor z (p^r) ≠ 0 ∧
      w.v (factor z (p^r)) = (levels hp r ht).total (p^r-1) := by
  have hn (j) (hj : j ∈ range (p^r-1)) : 1-z^(j+1) ≠ 0 := by
    have h := mem_range.mp hj
    exact sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by omega)
      ((show j+1 < p^r by omega).trans_le (Nat.pow_le_pow_right hp.pos hr))).symm
  have h₀ := prod_ne_zero_iff.mpr hn
  refine ⟨h₀,?_⟩
  unfold factor
  rw [w.product _ _ h₀,← floor_sum]
  apply sum_congr rfl
  intro j hj
  exact single hp hw hz hr ht (by omega) (by have := mem_range.mp hj;omega)

end TriplePrice.Charged.Moments
