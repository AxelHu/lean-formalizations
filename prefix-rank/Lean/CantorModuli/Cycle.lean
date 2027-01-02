module
public import CantorModuli.Full

/-!
# A two-level alphabet in all powers

At the bottleneck, a complete cycle sends the least populated
child to x-1 until a multiple of the denominator is reached.
-/

@[expose] public section
namespace CantorModuli
namespace Rule

variable (d : Rule)

def reverse : Rule := ⟨d.dst,d.src,d.hdst,d.hsrc⟩

def cycles : ℕ → List Rule
  | 0 => []
  | t+1 => d :: d.reverse :: cycles t

def profile (t : ℕ) := best occupied (d.cycles t)

def drop (x : ℕ) := d.reverse.low (d.low x)

theorem div_fixed {x : ℕ} (h : d.extra x = 0) : d.drop x = x := by
  have he := d.total x
  rw [h,add_zero] at he
  change d.dst * d.low x / d.src = x
  rw [he, Nat.mul_div_cancel_left _ d.hsrc]

theorem low_back (hd : d.dst < d.src) {j : ℕ} (h : d.extra (j+1) ≠ 0) :
    d.drop (j+1) = j := by
  have he := d.total (j+1)
  rw [Nat.mul_succ] at he
  have hw := d.rem_lt (j+1)
  change d.dst * d.low (j+1) / d.src = j
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul d.hsrc,Nat.mul_comm (j+1),Nat.mul_succ]
    omega
  rw [Nat.le_div_iff_mul_le d.hsrc,Nat.mul_comm]
  omega

theorem high_back (hd : d.dst < d.src) (x : ℕ) :
    d.reverse.low (d.low x+1) = x := by
  have he := d.total x
  have hw := d.rem_lt x
  change d.dst * (d.low x+1) / d.src = x
  rw [Nat.mul_succ]
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul d.hsrc,Nat.mul_comm (x+1),Nat.mul_succ]
    omega
  rw [Nat.le_div_iff_mul_le d.hsrc,Nat.mul_comm]
  omega

theorem interior (cop : d.dst.Coprime d.src) {j : ℕ} (hj : 0 < j) (hs : j < d.dst) :
    d.extra j ≠ 0 := by
  intro he
  have h : d.dst ∣ d.src * j := Nat.dvd_of_mod_eq_zero he
  exact hs.not_ge (Nat.le_of_dvd hj (cop.dvd_of_dvd_mul_left h))

theorem least_cycle (hd : d.dst < d.src) (cop : d.dst.Coprime d.src)
    (t x : ℕ) (hx : x < d.dst) :
    minimumCount (d.cycles t) x = x-t := by
  induction t generalizing x with
  | zero => simp [cycles, minimumCount]
  | succ t ih =>
    cases x with
    | zero => simp
    | succ j =>
      change minimumCount (d.cycles t) (d.drop (j+1)) = _
      rw [d.low_back hd (d.interior cop (Nat.succ_pos _) hx), ih _ (by omega)]
      omega

theorem unit_back {x : ℕ} (h : d.extra x = 0) (f : ℕ → ℚ) :
    d.step f x = f (d.low x) := by
  have he := d.total x
  rw [h,add_zero] at he
  have hq : (d.src:ℚ)*x / d.dst = d.low x := by
    rw [div_eq_iff d.pos.ne',mul_comm (d.low x:ℚ)]
    exact_mod_cast he.symm
  rw [d.exact_mean,hq,sub_self,zero_mul,add_zero]

theorem end_value (t : ℕ) : d.profile t d.dst = 1 := by
  apply (best_full _ _).mpr
  induction t with
  | zero => exact d.hdst
  | succ t ih =>
    change 0 < minimumCount (d.cycles t) (d.drop d.dst)
    rw [d.div_fixed (by simp [extra])]
    exact ih

/-- The exact horizon for an arbitrary initial multiplicity. -/
theorem cycle_full (hd : d.dst < d.src) (cop : d.dst.Coprime d.src) (t x : ℕ) :
    d.profile t x = 1 ↔ t < x ∨ d.dst ≤ x := by
  rcases Nat.lt_or_ge x d.dst with hx | hx
  · rw [profile,best_full,d.least_cycle hd cop _ x hx]
    omega
  have h : 1 ≤ d.profile t x := (d.end_value t).symm.trans_le (best_mono _ hx)
  exact iff_of_true ((best_le_one _ _).antisymm h) (.inr hx)

end Rule
end CantorModuli
