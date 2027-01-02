module
public import CantorModuli.Tolls

/-!
# A translation estimate for resonant holding times

Choose the smallest rate per unit displacement, then translate by
a multiple of its location. This keeps the entire block expensive.
-/

@[expose] public section
namespace CantorModuli.Rule
open Finset
variable (d : Rule)

theorem rate_add (i j : ℕ) : d.rate (i+j) ≤ d.rate i + d.rate j := by
  have he : d.extra (i+j) = (d.extra i + d.extra j) % d.dst := by
    unfold extra
    rw [Nat.mul_add]
    exact Nat.add_mod _ _ _
  unfold rate
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (mul_pos d.src_pos d.pos).le
  have hi := d.rem_lt i
  have hj := d.rem_lt j
  rcases Nat.lt_or_ge (d.extra i + d.extra j) d.dst with hl | hl
  · rw [he,Nat.mod_eq_of_lt hl,Nat.cast_add]
    have h := mul_nonneg (Nat.cast_nonneg (α := ℚ) (d.extra i))
      (Nat.cast_nonneg (d.extra j))
    linarith only [h]
  have hk : d.extra i + d.extra j - d.dst < d.dst := by omega
  have hm : d.extra (i+j) = d.extra i + d.extra j - d.dst := by
    rw [he,Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt hk]
  rw [hm,Nat.cast_sub hl,Nat.cast_add]
  have hi' : (d.extra i:ℚ) < d.dst := by exact_mod_cast hi
  have hj' : (d.extra j:ℚ) < d.dst := by exact_mod_cast hj
  linarith only [mul_pos (sub_pos.mpr hi') (sub_pos.mpr hj')]

theorem rate_multiple (a n : ℕ) : d.rate (n*a) ≤ n * d.rate a := by
  induction n with
  | zero => simp [rate,extra]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (d.rate_add _ _).trans (add_le_add_left ih _)

theorem block_shift {r : ℕ} (hr : 0 < r) (b : ℕ) :
    ∃ u, b ≤ u ∧ u ≤ b+r ∧ ∀ j, 0 < j → j ≤ r →
      (j:ℚ) * d.rate (u+j) ≤ (u+j:ℚ) * d.rate j := by
  let S := (range (r+1)).erase 0
  have mem : ∀ j, j ∈ S ↔ 0 < j ∧ j ≤ r := by
    intro j
    simp [S, Nat.pos_iff_ne_zero]
  have ne : S.Nonempty := ⟨r,(mem r).mpr ⟨hr,le_rfl⟩⟩
  obtain ⟨a,ha,hm⟩ := S.exists_min_image (fun n => d.rate n / n) ne
  have hp := ((mem a).mp ha).1
  have hab := ((mem a).mp ha).2
  let n := b / a + 1
  have hl : b < n*a := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hu : n*a ≤ b+r := by
    rw [show n = b/a+1 from rfl,Nat.succ_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hab
  refine ⟨n*a,hl.le,hu,?_⟩
  intro j hj h'
  have ha' : (0:ℚ) < a := by exact_mod_cast hp
  have hj' : (0:ℚ) < j := by exact_mod_cast hj
  have hv := (div_le_div_iff₀ ha' hj').mp (hm j ((mem j).mpr ⟨hj,h'⟩))
  have hz := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)
  have he := mul_le_mul_of_nonneg_left
    ((d.rate_add (n*a) j).trans (add_le_add_left (d.rate_multiple a n) _))
    (Nat.cast_nonneg j)
  rw [Nat.cast_mul]
  linarith only [he,hz]

end CantorModuli.Rule
