import PixelEvent

noncomputable section
namespace FlagRecovery.Curve.Grid
open MeasureTheory Set Real Filter


/-! Each request has a full open time interval. At a half-integer tie,
use the side that moves toward the centre of the requested square. -/

def tick (n : ℕ) := 1/(16*units n)
def residual (n j i : ℕ) :=
  (ordinate n j i:ℝ) + units n * centre n j i ^ 2 - Y n i

def slot (n j i : ℕ) :=
  if 0 < residual n j i then Ioo (centre n j i - tick n) (centre n j i)
  else Ioo (centre n j i) (centre n j i + tick n)

theorem tick_spec {n : ℕ} (h : 3 ≤ n) :
    0 < tick n ∧ tick n ≤ 1/16 ∧ units n * tick n = 1/16 := by
  have p := units_pos h
  unfold tick
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_,by field_simp⟩
  linarith [units_large h]

theorem slot_meas (n j i : ℕ) : MeasurableSet (slot n j i) := by
  unfold slot
  split <;> exact measurableSet_Ioo

theorem slot_time {n j i : ℕ} {s : ℝ} (h : 3 ≤ n)
    (r : j < rows n) (hi : i < targets n) (a : s ∈ slot n j i) :
    s ∈ Icc (1/2:ℝ) 2 := by
  obtain ⟨c,d⟩ := centre_ok h r hi
  have l := (tick_spec h).2.1
  unfold slot at a
  split at a <;> constructor <;> linarith [a.1,a.2]

theorem slot_length {n j i : ℕ} (h : 3 ≤ n)
    (r : j < rows n) (hi : i < targets n) :
    clock.real (slot n j i) = tick n := by
  have sub : slot n j i ⊆ time := by
    intro s a
    obtain ⟨l,u⟩ := slot_time h r hi a
    exact ⟨by linarith,u⟩
  rw [clock,measureReal_restrict_apply (slot_meas _ _ _),
    inter_eq_self_of_subset_left sub]
  have v := (tick_spec h).1
  unfold slot
  split <;> rw [Real.volume_real_Ioo_of_le (by linarith)] <;> ring

theorem slot_displacement {n j i : ℕ} {s : ℝ} (h : 3 ≤ n)
    (r : j < rows n) (hi : i < targets n) (a : s ∈ slot n j i) :
    Half (units n * (s-centre n j i)) ∧
      Half (residual n j i + units n * (s-centre n j i) * (s+centre n j i)) := by
  obtain ⟨l,u⟩ := slot_time h r hi a
  obtain ⟨lo,up⟩ := centre_ok h r hi
  have sum : 0 < s + centre n j i := by linarith
  have maxsum : s + centre n j i ≤ 4 := by linarith
  have prod := (tick_spec h).2.2
  have p := units_pos h
  have b : -(1/2:ℝ) ≤ residual n j i ∧ residual n j i ≤ 1/2 := round_gap n j i
  unfold slot at a
  split at a
  next pos =>
    have neg := mul_neg_of_pos_of_neg p (sub_neg.mpr a.2)
    have m : -(1/16:ℝ) ≤ units n * (s-centre n j i) := by
      have t := mul_le_mul_of_nonneg_left
        (show -(tick n) ≤ s-centre n j i by linarith [a.1]) p.le
      linarith
    have bound := mul_le_mul_of_nonneg_right m sum.le
    have z := mul_neg_of_neg_of_pos neg sum
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith [b.2]⟩⟩
  next neg =>
    have pos := mul_pos p (sub_pos.mpr a.1)
    have m : units n * (s-centre n j i) ≤ 1/16 := by
      have t := mul_le_mul_of_nonneg_left
        (show s-centre n j i ≤ tick n by linarith [a.2]) p.le
      linarith
    have bound := mul_le_mul_of_nonneg_right m sum.le
    have z := mul_pos pos sum
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith [b.1],by linarith⟩⟩

theorem slot_visit {n j i : ℕ} {s : ℝ} (h : 3 ≤ n)
    (r : j < rows n) (hi : i < targets n) (a : s ∈ slot n j i) :
    visit n (source n j i) (goal n i) s := by
  have eq : units n * centre n j i = (X n i:ℝ) - 16*j :=
    mul_div_cancel₀ _ (units_pos h).ne'
  obtain ⟨x,y⟩ := slot_displacement h r hi a
  rw [mul_sub,eq] at x
  unfold visit source goal
  dsimp
  push_cast
  constructor
  · convert x using 1
    ring
  · convert y using 1
    unfold residual
    ring

end FlagRecovery.Curve.Grid
