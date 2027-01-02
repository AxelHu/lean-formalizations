module
public import CantorModuli.Restart

/-!
# Upper bound at the inverse holding time

All constants are numerical. They do not depend on the alphabet, the
fractional parts of the ratio, or the number of cycles.
-/

@[expose] public section
namespace CantorModuli.Rule
variable (d : Rule)

theorem first_wait (hd : d.dst < d.src) (cop : d.dst.Coprime d.src)
    (h : 1 < d.dst) : 2 ≤ d.clockSum 1 := by
  simp only [clockSum,Finset.sum_range_one,Nat.cast_zero,zero_add]
  rw [le_div_iff₀ (d.rate_pos cop (Nat.zero_lt_succ _) h)]
  have hs : (d.dst:ℚ) < d.src := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ d.src_pos
  linarith only [d.rate_upper 1,hs,d.pos]

theorem window_constants {R r v : ℕ} (hR : 0 < R) (hr : R ≤ 128*(r+1))
    {M : ℚ} (hM : 64*M ≤ 3*v) :
    (v:ℚ)/(r+1:ℚ) + 1280/R*M ≤ 256/R*v := by
  have hq : (0:ℚ) < R := by exact_mod_cast hR
  have hj : (R:ℚ) ≤ 128*(r+1:ℚ) := by exact_mod_cast hr
  have ht := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg v)
  have ht' : (v:ℚ)/(r+1:ℚ) ≤ 128/R*v := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hq]
    linarith only [ht]
  apply (add_le_add_left ht' _).trans
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hM,Nat.cast_nonneg (α:=ℚ) v]) hq.le

theorem time_upper (hd : d.dst < d.src) (cop : d.dst.Coprime d.src)
    (R : ℕ) (hR : 0 < R) (hr : R < d.dst)
    (t : ℕ) (ht : d.clockSum R ≤ t) (L : ℕ) :
    d.profile t L ≤ 256 / R * L := by
  induction R using Nat.strong_induction_on generalizing t L with
  | ind R ih =>
    have hr' : (0:ℚ) < R := by exact_mod_cast hR
    by_cases hL : L = 0
    · simp [hL]
    by_cases hsmall : R < 128
    · apply (d.profile_le _ _).trans
      rw [div_mul_eq_mul_div,le_div_iff₀ hr',one_mul]
      exact_mod_cast (show R ≤ 256*L by omega)
    let H := R/4
    let r := R/128
    let v := t/2
    let u := t-v
    have h1 : (2:ℚ) ≤ t :=
      ((d.first_wait hd cop (by omega)).trans (d.clock_mono hR)).trans ht
    have h2 : 2 ≤ t := by exact_mod_cast h1
    have hv : (0:ℚ) < v := by exact_mod_cast (show 0 < v by unfold v; omega)
    have hH : 0 < H := by unfold H; omega
    have hrp : 0 < r := by unfold r; omega
    have hh : H < R := by unfold H; omega
    have hu : d.clockSum H ≤ u := by
      have ha := (d.clock_multi cop (k := 2) hH (by unfold H; omega) hr).trans ht
      have hb : (t:ℚ) ≤ 2*u := by exact_mod_cast (show t ≤ 2*u by unfold u v; omega)
      norm_num at ha
      linarith only [ha,hb]
    have hmc : 64 * d.clockSum r ≤ 3*v := by
      have ha := (d.clock_multi cop (k := 64) hrp (by unfold r; omega) hr).trans ht
      have hb : (t:ℚ) ≤ 3*v := by exact_mod_cast (show t ≤ 3*v by unfold v; omega)
      simpa using ha.trans hb
    have hi : ∀ j : ℕ, 0 < j → j ≤ r → d.profile u j ≤ 1280/R*j := by
      intro j _ _
      refine (ih H hh hH (hh.trans hr) u hu j).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [div_le_div_iff₀ (by exact_mod_cast hH) hr']
      exact_mod_cast (show 256 * R ≤ 1280 * H by unfold H; omega)
    have hk := d.restart hd cop u v L (r := r) (by unfold r; omega) hi
    rw [show u+v=t by unfold u v; omega] at hk
    apply le_of_mul_le_mul_left _ hv
    apply hk.trans
    refine (mul_le_mul_of_nonneg_left
      (window_constants (r := r) hR (by unfold r; omega) hmc) (Nat.cast_nonneg L)).trans ?_
    exact le_of_eq (by ring)

end CantorModuli.Rule
