import CarrierLength

/-! A payment for a cylinder selected by an arbitrary covering rule.
Continue the experiment for m more steps after the selection. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real Tree MeasureTheory

variable {p H : ℝ} {K : Set Point} {m : ℕ}

theorem Centered.window_at (c : Centered p) (hm : 0 < m)
    (w : Path) (alive : excess p w < H) :
    √(m:ℝ) * live p H m w ≤ 721*(H+5-excess p w) := by
  let R := √(m:ℝ)
  have pm : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have one : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have lo : 1 ≤ R := by simpa [R] using sqrt_le_sqrt one
  have sq : R^2 = m := sq_sqrt pm.le
  have r : R ≤ m := by nlinarith
  let x := deficit p (H+3) m w
  have a : 0 ≤ x := by unfold x deficit; linarith only [alive,(c.close m w).2]
  have b : x ≤ H+5-excess p w := by unfold x deficit; linarith only [(c.close m w).1]
  change R * _ ≤ _
  rcases le_or_gt x (R+14) with cap|big
  · have s := c.barrier (by linarith only [lo] : 0 ≤ R) H m w (by linarith) cap
    have t : (m:ℝ)+48*R*(R+14) ≤ m*721 := by linarith only [r,sq]
    have v := mul_le_mul_of_nonneg_right t a
    have u := mul_le_mul_of_nonneg_left b pm.le
    change (m:ℝ)*R*live p H m w ≤ bill R m x at s
    unfold bill at s
    apply le_of_mul_le_mul_left _ pm
    linarith only [s,v,u,mul_nonneg (le_trans zero_le_one lo) (sq_nonneg x)]
  · have t := mul_le_mul_of_nonneg_left (c.1.unit H m w).2
      (le_trans zero_le_one lo)
    linarith only [big,b,lo,t]

theorem paid_alive (h : Range p) (w : Path) (alive : excess p w < H) :
    mass p w * (H + 5 - excess p w) ≤ 5*exp H*size w := by
  have a : exp (H - excess p w) * mass p w = exp H * size w := by
    rw [excess,exp_sub,exp_sub,exp_log (h.mass_pos w),exp_log (size_pos w)]
    field_simp [(h.mass_pos w).ne',(size_pos w).ne']
  have b : H + 5 - excess p w ≤ 5*exp (H-excess p w) := by
    linarith only [alive,add_one_le_exp (H-excess p w)]
  linarith only [a,mul_le_mul_of_nonneg_left b (h.mass_pos w).le]

theorem live_measure (k : Attractor K) (h : Range p) (w : Path) (m : ℕ) (H : ℝ) :
    (source k h).real (cyl K w \ hitSet K p H m w) = mass p w * live p H m w := by
  rw [measureReal_diff (hit_sub k _ _ _ _) (hit_compact k _ _ _ _).measurableSet,
      source_mass,hit_mass]
  ring

theorem Centered.payment (k : Attractor K) (c : Centered p) (hm : 0 < m)
    (w : Path) (H : ℝ) :
    √(m:ℝ) * (source k c.1).real (cyl K w \ hitSet K p H m w) ≤
      3605*exp H*size w := by
  rw [live_measure]
  rcases lt_or_ge (excess p w) H with alive|stop
  · have b := mul_le_mul_of_nonneg_left (c.window_at hm w alive) (c.1.mass_pos w).le
    linarith only [b,paid_alive c.1 w alive]
  · rw [live_dead stop,mul_zero,mul_zero]
    exact mul_nonneg (by positivity) (size_pos w).le

end Critical.Cantor.Walk
