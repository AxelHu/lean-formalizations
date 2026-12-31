import CheapDescendant
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Survival in a cheap subtree. The local height is chosen relative
to the score at its root, even if that score is very negative. -/
noncomputable section
namespace Critical.Cantor.Walk
open Tree Real MeasureTheory

variable {p B : ℝ} {K : Set Point} {s : Finset Path} {n : ℕ} {u : Path}

def localHeight (p B : ℝ) (u : Path) := excess p u + B/2 + 5

theorem Centered.window_below (c : Centered p) (b : 0 < B) (u : Path) (a : 0 < n) :
    min (B+1) (√(n:ℝ)) ≤ 168*√(n:ℝ)*live p (localHeight p B u) (n+n) u := by
  have r : 1 ≤ √(n:ℝ) := by
    have e : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from a)
    simpa using sqrt_le_sqrt e
  have t := sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have lo : 1 ≤ min (B+1) (√(n:ℝ)) := le_min (by linarith) r
  have h := c.lower_window (by linarith only [r] : 28 ≤ 28*√(n:ℝ))
    (localHeight p B u) (n+n) u (by rw [Nat.cast_add]; linarith only [t])
    (by linarith only [lo] : 0 ≤ min (B+1) (√(n:ℝ))/2)
    (by linarith only [min_le_right (B+1) (√(n:ℝ)),r])
    (by unfold deficit localHeight; linarith only [(c.close (n+n) u).2,min_le_left (B+1) (√(n:ℝ))])
  linarith only [h]

theorem cheap_factor (b : 0 < B) :
    3605*exp (5-B/2)*(5/6)^120 ≤ 1/336 := by
  have t : exp (5-B/2) ≤ exp 5 := exp_le_exp.mpr (by linarith)
  have eq : exp 5 = (exp 1)^5 := by simp
  rw [eq] at t
  have r := t.trans (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 5)
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 3605)) (by positivity))
  norm_num

theorem cheap_payment (h : Range p) (b : 0 < B)
    (cost : price s ≤ exp (-B)*(5/6)^120*size u) :
    3605*exp (localHeight p B u)*price s ≤ mass p u/336 := by
  have x : exp (localHeight p B u) * exp (-B) * size u =
      mass p u * exp (5-B/2) := by
    rw [← exp_add,localHeight,excess,
      show log (mass p u) - log (size u) + B/2 + 5 + -B =
        (log (mass p u) - log (size u)) + (5-B/2) by ring,
      exp_add,exp_sub,exp_log (h.mass_pos _),exp_log (size_pos _)]
    field_simp [(size_pos _).ne']
  apply (mul_le_mul_of_nonneg_left cost (show 0 ≤ 3605*exp (localHeight p B u) by positivity)).trans
  have y := congrArg (fun z : ℝ => 3605 * z * (5/6)^120) x
  linarith only [y,mul_le_mul_of_nonneg_left (cheap_factor b) (h.mass_pos u).le]

theorem Centered.local_lower (k : Attractor K) (c : Centered p) (b : 0 < B)
    (a : 0 < n) (below : Below u s) (time : ByDepth n s)
    (cost : price s ≤ exp (-B)*(5/6)^120*size u) :
    mass p u/336 * min (B+1) (√(n:ℝ)) ≤
      √(n:ℝ)*(source k c.1).real (cyl K u \ covered K s) := by
  have x := (c.look_ahead k (localHeight p B u) a below time).trans
    (cheap_payment c.1 b cost)
  have r : (1:ℝ) ≤ √(n:ℝ) := by
    have e : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from a)
    simpa using sqrt_le_sqrt e
  have t : 1 ≤ min (B+1) (√(n:ℝ)) := le_min (by linarith) r
  have y := mul_le_mul_of_nonneg_left t (c.1.mass_pos u).le
  have z := mul_le_mul_of_nonneg_left (c.window_below b u a) (c.1.mass_pos u).le
  linarith only [x,y,z]

end Critical.Cantor.Walk
