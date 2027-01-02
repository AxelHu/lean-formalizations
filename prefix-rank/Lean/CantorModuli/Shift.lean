module
public import CantorModuli.Subadditive

/-!
# The time change grows at least linearly, including at resonances
-/

@[expose] public section
namespace CantorModuli.Rule
open Finset
variable (d : Rule)

theorem clock_mono : Monotone d.clockSum := by
  intro r R hr
  exact sum_le_sum_of_subset_of_nonneg (range_mono hr)
    (fun j _ _ => div_nonneg (by positivity) (d.rate_nonneg _))

theorem clock_pos (cop : d.dst.Coprime d.src) {r : ℕ} (hr : 0 < r) (hu : r < d.dst) :
    0 < d.clockSum r := by
  apply sum_pos
  · intro j hj
    exact div_pos (by positivity) (d.rate_pos cop (Nat.succ_pos _) (by have := mem_range.mp hj; omega))
  exact nonempty_range_iff.mpr hr.ne'

theorem clock_shift (cop : d.dst.Coprime d.src) {b r R : ℕ}
    (hr : 0 < r) (h : b+2*r ≤ R) (hu : R < d.dst) :
    d.clockSum b + d.clockSum r ≤ d.clockSum R := by
  obtain ⟨u,hb,hl,hj⟩ := d.block_shift hr b
  have hv : u+r ≤ R := by omega
  refine le_trans ?_ (d.clock_mono hv)
  unfold clockSum
  rw [sum_range_add]
  apply add_le_add (d.clock_mono hb)
  apply sum_le_sum
  intro j hk
  have hj' := mem_range.mp hk
  rw [div_le_div_iff₀ (d.rate_pos cop (Nat.succ_pos j) (by omega))
    (d.rate_pos cop (Nat.succ_pos (u+j)) (by omega))]
  have he := hj (j+1) (Nat.succ_pos _) hj'
  rw [← Nat.add_assoc] at he
  simpa [Nat.cast_add,add_comm,add_assoc,add_left_comm] using he

theorem clock_multi (cop : d.dst.Coprime d.src) {k r R : ℕ}
    (hr : 0 < r) (h : k*(2*r) ≤ R) (hu : R < d.dst) :
    (k:ℚ)*d.clockSum r ≤ d.clockSum R := by
  induction k generalizing R with
  | zero => simpa [clockSum] using d.clock_mono (Nat.zero_le R)
  | succ k ih =>
    rw [Nat.succ_mul] at h
    rw [Nat.cast_succ,add_mul,one_mul]
    have hk : k * (2*r) < d.dst := by omega
    exact (add_le_add_left (ih le_rfl hk) _).trans (d.clock_shift cop hr h hu)

end CantorModuli.Rule
