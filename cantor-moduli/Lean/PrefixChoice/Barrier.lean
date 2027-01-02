module
public import PrefixChoice.Payoff

/-!
# A deterministic quadratic barrier

A finite list certified to spend 8 h² below the cap moves a call or
put strike by h, at cost at most eight. The transfer works on either
side of a moving level and uses the realized squares, path by path.
-/

@[expose] public section
namespace CantorModuli.Swing

def bill (h t s v z : ℚ) : ℚ :=
  (t+s*z)^2 + h*(t+s*z) + v - 8*h^2

variable {s t h a D v : ℚ} {d : Rule} {p : List Rule} {x : ℕ}
  {f : ℚ → ℚ}

theorem settle (hs : s = 1 ∨ s = -1) (d : Rule) (a t h v : ℚ) (x : ℕ) :
    d.mean (fun i =>
      bill h t s (v-(d.value a x i-a*x)^2) (d.value a x i)) =
    bill h t s v (a*x) := by
  have idn (i : ℕ) :
      bill h t s (v-(d.value a x i-a*x)^2) (d.value a x i) =
      bill h t s v (a*x)+(2*(t+s*(a*x))+h)*s*(d.value a x i-a*x) := by
    rcases hs with rfl|rfl <;> unfold bill <;> ring
  rw [d.mean_eq idn,d.mean_add,d.mean_const,d.mean_mul,d.mean_sub,
    d.mean_value,d.mean_const]
  ring

structure Barrier (s t h D : ℚ) (f : ℚ → ℚ) : Prop where
  sign : s = 1 ∨ s = -1
  height : 0 < h
  pos : ∀ z, 0 ≤ f z
  active : ∀ z, 0 ≤ z → 0 < t+s*z → t+s*z < 2*h → 0 < z ∧ z ≤ D
  pays : ∀ (p : List Rule) (a : ℚ) (x : ℕ), 0 < a → 2*h ≤ t+s*(a*x) →
    t+s*(a*x) ≤ 2*run p a x f

namespace Barrier
variable (c : Barrier s t h D f)

include c

theorem outside (ha : 0 < a) (hv : v ≤ 8*h^2)
    (hl : -h ≤ t+s*(a*x)) (hu : t+s*(a*x) ≤ 3*h)
    (ho : t+s*(a*x) ≤ 0 ∨ 2*h ≤ t+s*(a*x) ∨ v ≤ 0) :
    bill h t s v (a*x) ≤ 8*h*run p a x f := by
  have nn := mul_nonneg (show 0 ≤ 8*h by linarith only [c.height])
    (run_nonneg p a x c.pos)
  unfold bill
  rcases le_or_gt (t+s*(a*x)) 0 with low | live
  · linarith only [nn,hv,mul_nonpos_of_nonpos_of_nonneg low (sub_nonneg.mpr hl)]
  rcases le_or_gt (2*h) (t+s*(a*x)) with high | small
  · linarith only [hv,mul_le_mul_of_nonneg_right hu live.le,
      mul_le_mul_of_nonneg_left (c.pays p a x ha high) c.height.le]
  have last := (ho.resolve_left live.not_ge).resolve_left small.not_ge
  linarith only [nn,last,mul_le_mul_of_nonneg_right small.le live.le,
    mul_le_mul_of_nonneg_left small.le c.height.le,sq_nonneg h]

theorem account (ha : 0 < a) (cap : StepCap h p a)
    (cost : Spend D p a x v) (hv : v ≤ 8*h^2)
    (hl : -h ≤ t+s*(a*x)) (hu : t+s*(a*x) ≤ 3*h) :
    bill h t s v (a*x) ≤ 8*h*run p a x f := by
  induction p generalizing v a x with
  | nil =>
    refine c.outside ha hv hl hu ?_
    by_cases low : t+s*(a*x) ≤ 0
    · exact .inl low
    by_cases high : 2*h ≤ t+s*(a*x)
    · exact .inr (.inl high)
    have active := c.active (a*x) (mul_nonneg ha.le (Nat.cast_nonneg _))
      (lt_of_not_ge low) (lt_of_not_ge high)
    rcases cost with top | zero | last
    · exact False.elim (not_lt.mpr active.2 top)
    · simp [zero] at active
    exact .inr (.inr last)
  | cons d p ih =>
    rcases le_or_gt (t+s*(a*x)) 0 with low | pos
    · exact c.outside ha hv hl hu (.inl low)
    rcases le_or_gt (2*h) (t+s*(a*x)) with high | low
    · exact c.outside ha hv hl hu (.inr (.inl high))
    have active := c.active (a*x) (mul_nonneg ha.le (Nat.cast_nonneg _)) pos low
    rcases cost with top | zero | rest
    · exact False.elim (not_lt.mpr active.2 top)
    · simp [zero] at active
    rw [← settle c.sign d,run_cons,← d.mean_mul]
    apply d.mean_mono
    intro i hi
    have step := d.value_bounds ha x i
    have sign := c.sign
    have lim := cap.1
    have lo : -h ≤ t+s*d.value a x i := by
      rcases sign with eq | eq <;> rw [eq] at pos ⊢ <;> linarith only [pos,step,lim]
    have up : t+s*d.value a x i ≤ 3*h := by
      rcases sign with eq | eq <;> rw [eq] at low ⊢ <;> linarith only [low,step,lim]
    exact ih (d.unit_pos ha) cap.2 (rest i hi)
      ((sub_le_self _ (sq_nonneg _)).trans hv) lo up

theorem move (ha : 0 < a) (cap : StepCap h p a)
    (cost : Spend D p a x (8*h^2)) :
    ramp s t (a*x) ≤ 8*run p a x f := by
  have nn := run_nonneg p a x c.pos
  apply max_le _ (by linarith only [nn])
  rcases le_or_gt (t+s*(a*x)) 0 with low | pos
  · linarith only [nn,low]
  rcases le_or_gt (2*h) (t+s*(a*x)) with high | low
  · linarith only [nn,c.pays p a x ha high]
  have hh := c.account ha cap cost le_rfl (by linarith only [pos,c.height])
    (by linarith only [low,c.height])
  unfold bill at hh
  apply le_of_mul_le_mul_left _ c.height
  linarith only [hh,sq_nonneg (t+s*(a*x))]

end Barrier
end CantorModuli.Swing
