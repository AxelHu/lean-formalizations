module
public import CantorModuli.Cycle

/-!
# Heat equation of an alternating pair

The coefficient is exact even when rounding is very unlikely.
It is zero precisely at a divisible state.
-/

@[expose] public section
namespace CantorModuli.Rule
variable (d : Rule)

def rate (j : ℕ) : ℚ :=
  (d.extra j:ℚ) * (d.dst - (d.extra j:ℚ)) / (d.src*(d.dst:ℚ))

theorem total_rat (j : ℕ) : (d.dst:ℚ)*d.low j + d.extra j = (d.src:ℚ)*j := by
  exact_mod_cast d.total j

theorem rate_nonneg (j : ℕ) : 0 ≤ d.rate j := by
  have he : (d.extra j:ℚ) < d.dst := by exact_mod_cast d.rem_lt j
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr he.le))
    (mul_pos d.src_pos d.pos).le

theorem rate_pos (cop : d.dst.Coprime d.src) {j : ℕ} (hj : 0 < j) (hl : j < d.dst) :
    0 < d.rate j := by
  have he : (d.extra j:ℚ) < d.dst := by exact_mod_cast d.rem_lt j
  have hp : (0:ℚ) < d.extra j := by
    exact_mod_cast (Nat.pos_of_ne_zero (d.interior cop hj hl))
  exact div_pos (mul_pos hp (sub_pos.mpr he)) (mul_pos d.src_pos d.pos)

theorem rate_upper (j : ℕ) : 4 * (d.src:ℚ) * d.rate j ≤ d.dst := by
  rw [rate, ← mul_div_assoc,div_le_iff₀ (mul_pos d.src_pos d.pos)]
  have hn := mul_nonneg d.src_pos.le (sq_nonneg ((d.dst:ℚ)-2*d.extra j))
  linarith only [hn]

theorem one_step (f : ℕ → ℚ) (x : ℕ) :
    d.step f x = f (d.low x) + (d.extra x:ℚ) / d.dst * slope f (d.low x) := by
  rw [d.exact_mean,← d.total_rat]
  field_simp [d.pos.ne']
  ring

theorem lazy (hd : d.dst < d.src) (f : ℕ → ℚ) (j : ℕ) :
    d.step (d.reverse.step f) (j+1) = f (j+1) +
      d.rate (j+1) * (slope f (j+1)-slope f j) := by
  let x := j+1
  have hl : d.reverse.step f (d.low x) =
      f (j+1) - (d.extra x:ℚ) / d.src * slope f j := by
    by_cases he : d.extra x = 0
    · have he' : d.reverse.extra (d.low x) = 0 := by
        have hz := d.total x
        rw [he,add_zero] at hz
        change d.dst*d.low x % d.src = 0
        rw [hz,Nat.mul_mod_right]
      rw [d.reverse.unit_back he',show d.reverse.low (d.low x) = x from d.div_fixed he,he]
      simp [x]
    have h' : d.reverse.low (d.low x) = j := d.low_back hd he
    rw [d.reverse.exact_mean,h']
    change f j + (d.dst * (d.low x:ℚ)/d.src - j) * slope f j = _
    have hz := d.total_rat x
    rw [eq_sub_iff_add_eq.mpr hz]
    unfold slope x
    rw [Nat.cast_succ]
    field_simp [d.src_pos.ne']
    ring
  have hh : d.reverse.step f (d.low x+1) =
      f x + (d.dst - (d.extra x:ℚ)) / d.src * slope f x := by
    rw [d.reverse.exact_mean,d.high_back hd]
    change f x + (d.dst * ((d.low x+1:ℕ):ℚ)/d.src - x) * slope f x = _
    rw [Nat.cast_succ,mul_add,eq_sub_iff_add_eq.mpr (d.total_rat x)]
    field_simp [d.src_pos.ne']
    ring
  rw [d.one_step]
  change d.reverse.step f (d.low x) + (d.extra x:ℚ)/d.dst *
    (d.reverse.step f (d.low x+1)-d.reverse.step f (d.low x)) = _
  rw [hl,hh]
  unfold rate x
  field_simp [d.src_pos.ne',d.pos.ne']
  ring

theorem evolution (hd : d.dst < d.src) (t j : ℕ) :
    d.profile t (j+1) - d.profile (t+1) (j+1) =
      d.rate (j+1) * (slope (d.profile t) j - slope (d.profile t) (j+1)) := by
  have h : d.profile (t+1) = d.step (d.reverse.step (d.profile t)) := rfl
  rw [h, d.lazy hd]
  ring

end CantorModuli.Rule
