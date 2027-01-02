module
public import TriplePrice.CyclotomicLayers
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Roots
open Finset

variable {K : Type*} [Field K] [CharZero K] {w : Profile.Value K}
variable {p n r a b N : ℕ} {z : K}

theorem single (hp : p.Prime) (hw : w.v p = 1) (hz : IsPrimitiveRoot z (p^(n+1)))
    (hr : r ≤ n+1) (ht : 0 ≤ w.v (1-z)) {k : ℕ} (hk : 0 < k) (hk' : k < p^r) :
    w.v (1-z^k) = (levels hp r ht).cost 0 k := by
  obtain ⟨i,m,hm,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp.ne_one
  have hi : i < r := (Nat.pow_lt_pow_iff_right hp.one_lt).mp
    ((Nat.le_of_dvd hk (e ▸ Nat.dvd_mul_right _ _ : p^i ∣ k)).trans_lt hk')
  rw [e, cost hp ht hi hm, separation w hp hw hz (by omega) hm]

theorem two (hp : p.Prime) (hw : w.v p = 1) (hz : IsPrimitiveRoot z (p^(n+1)))
    (hr : r ≤ n+1) (ht : 0 ≤ w.v (1-z)) (ha : a < b) (hb : b < p^r) :
    w.v (z^a-z^b) = (levels hp r ht).cost a b := by
  have hn : 0 < p^(n+1) := pow_pos hp.pos _
  have hk := Nat.sub_pos_of_lt ha
  have ht' := (Nat.sub_le b a).trans_lt hb
  have h₀ := sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hk.ne'
    (ht'.trans_le (Nat.pow_le_pow_right hp.pos hr))).symm
  have hf : z^a-z^b = z^a*(1-z^(b-a)) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le ha.le]
  rw [hf, w.mul (pow_ne_zero _ (hz.ne_zero hn.ne')) h₀,
    power w (hz.ne_zero hn.ne'), unit w hn hz, mul_zero, zero_add,
    single hp hw hz hr ht hk ht', difference _ ha.le]

theorem bound (hp : p.Prime) (hw : w.v p = 1) (hz : IsPrimitiveRoot z (p^(n+1)))
    (hr : r ≤ n+1) (ht : 0 ≤ w.v (1-z)) (ha : a < p^r) (hb : b < p^r) :
    (scalarLevel w).ok (z^a-z^b) ((levels hp r ht).cost b a) := by
  intro hn
  rcases lt_trichotomy a b with h|h|h
  · rw [two hp hw hz hr ht h hb]
    exact le_of_eq (by simp only [Layers.cost, eq_comm])
  · exact (hn (by rw [h, sub_self])).elim
  rw [switch w (sub_ne_zero.mp hn).symm, two hp hw hz hr ht h ha]

/-- Reverse the differences in the Newton denominator, without discarding
the zero index of its original product. -/
theorem denominator (hp : p.Prime) (hw : w.v p = 1) (hz : IsPrimitiveRoot z (p^(n+1)))
    (hr : r ≤ n+1) (ht : 0 ≤ w.v (1-z)) (hN : N < p^r) :
    newton z N (z^N) ≠ 0 ∧ w.v (newton z N (z^N)) = (levels hp r ht).total N := by
  have hN' := hN.trans_le (Nat.pow_le_pow_right hp.pos hr)
  have hn (j) (hj : j ∈ range N) : z^N-z^j ≠ 0 := by
    have h := mem_range.mp hj
    exact sub_ne_zero.mpr fun e => h.ne' (hz.pow_inj hN' (h.trans hN') e)
  have hn' := prod_ne_zero_iff.mpr hn
  refine ⟨hn', ?_⟩
  let L := levels hp r ht
  unfold newton
  rw [w.product _ _ hn', ← floor_sum, ← sum_range_reflect (fun j => L.cost 0 (j+1)) N]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [switch w (sub_ne_zero.mp (hn j hj)).symm, two hp hw hz hr ht h hN,
    difference _ h.le, show N-1-j+1 = N-j by omega]

end TriplePrice.Charged.Roots
