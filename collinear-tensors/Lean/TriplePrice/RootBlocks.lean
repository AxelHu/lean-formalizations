module
public import TriplePrice.FullRootFactor
public import TriplePrice.NewtonBatches

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Roots
open Finset

variable {K : Type*} [Field K] [CharZero K] {w : Profile.Value K}
    {p r s k N : ℕ} {z : K}

def recip (z : K) (i : ℕ) := (1-z^i)⁻¹

omit [CharZero K] in
theorem drop (hp : p.Prime) (hz : IsPrimitiveRoot z (p^(r+1))) :
    IsPrimitiveRoot (z^p) (p^r) := hz.pow (pow_pos hp.pos _) (pow_succ' _ _)

theorem depth (hp : p.Prime) (hw : w.v p = 1)
    (hz : IsPrimitiveRoot z (p^(r+s+1))) :
    IsPrimitiveRoot (z^(p^r)) (p^(s+1)) ∧ w.v (z^(p^r)-1) = A p / (p:ℝ)^s := by
  have h := hz.pow (pow_pos hp.pos _) (show p^(r+s+1) = p^r*p^(s+1) by
    rw [← pow_add, add_assoc])
  have h₀ := h.ne_one (one_lt_pow₀ hp.one_lt (by omega))
  exact ⟨h,(switch w h₀.symm).trans (distance w hp hw h)⟩

theorem layer_cap (hp : p.Prime) (hw : w.v p = 1) (hr : 0 < r)
    (hz : IsPrimitiveRoot z (p^(r+s+1))) (ht : 0 ≤ w.v (1-z)) :
    (levels hp r ht).cap = A p / (p:ℝ)^(s+1) := by
  have h₀ := (p_pos hp.two_le).ne'
  rw [cap hp ht hr, distance w hp hw hz, show r+s=r-1+(s+1) by omega, pow_add]
  field_simp

theorem block (hp : p.Prime) (hw : w.v p = 1) (hr : 0 < r) (s : ℕ)
    (hz : IsPrimitiveRoot z (p^(r+s+1))) :
    BlockRoots (scalarLevel w) z (p^r) (recip z) (A p / (p:ℝ)^s) (A p / (p:ℝ)^(s+1)) := by
  refine ⟨fun _ => (unit w (pow_pos hp.pos _) hz).ge, fun _ => (depth hp hw hz).2.ge,?_⟩
  intro i hi hi'
  have hle : r ≤ r+s+1 := by omega
  have hn := sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hi.ne'
    (hi'.trans_le (Nat.pow_le_pow_right hp.pos hle))).symm
  refine ⟨mul_inv_cancel₀ hn,fun _ => ?_⟩
  have ht : 0 ≤ w.v (1-z) := by
    rw [distance w hp hw hz]
    exact div_nonneg (levels_pos hp.two_le).1.le (by positivity)
  rw [recip, inverse w hn, neg_le_neg_iff, single hp hw hz hle ht hi hi',
    ← layer_cap hp hw hr hz ht]
  exact Layers.top _ _ _

theorem first (hp : p.Prime) (hw : w.v p = 1) (hr : 0 < r)
    (hz : IsPrimitiveRoot z (p^(r+2))) :
    BlockRoots (scalarLevel w) z (p^r) (recip z) (B p) (C p) := by
  have e : A p / (p:ℝ)^(1+1) = C p := by unfold C B;ring
  simpa only [e, pow_one,B] using block hp hw hr 1 hz

theorem second (hp : p.Prime) (hw : w.v p = 1) (hr : 0 < r)
    (hz : IsPrimitiveRoot z (p^(r+2))) :
    BlockRoots (scalarLevel w) (z^p) (p^r) (recip (z^p)) (A p) (B p) := by
  simpa only [B, pow_zero,div_one,zero_add,pow_one] using block hp hw hr 0 (drop hp hz)

theorem low (hp : p.Prime) (hw : w.v p = 1) (hr : 0 < r)
    (hz : IsPrimitiveRoot z (p^(r+2))) (hk : k < p^r) (hN : N < p^r) :
    ∃ L : Layers (Fin r), L.cap = C p ∧
      (∀ j < N, (scalarLevel w).ok (z^k-z^j) (L.cost j k)) ∧
      (scalarLevel w).ok (newton z N (z^N))⁻¹ (-L.total N) := by
  have ht : 0 ≤ w.v (1-z) := by
    rw [distance w hp hw hz]
    exact div_nonneg (levels_pos hp.two_le).1.le (by positivity)
  have hle : r ≤ r+1+1 := by omega
  obtain ⟨hn,he⟩ := denominator hp hw hz hle ht hN
  refine ⟨levels hp r ht,?_,fun _ hj => bound hp hw hz hle ht hk (hj.trans hN),fun _ => ?_⟩
  · rw [layer_cap hp hw hr hz ht, C, B]
    ring
  rw [inverse w hn, he]

end TriplePrice.Charged.Roots
