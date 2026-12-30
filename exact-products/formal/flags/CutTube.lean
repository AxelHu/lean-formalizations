import RareEvent

/-!
The two directions have the same distinguished entry, equal to one.
After projecting onto a scalar coordinate where their slopes differ,
two thin tubes force the tail parameter into a short interval. The
centre only has to exist separately for each rival.
-/

noncomputable section
namespace FlagRecovery.Posterior
open Real MeasureTheory Set
open scoped ENNReal

/-- Projected error in the first tube minus projected error in the
second tube, after using their common distinguished coordinate. -/
theorem tube_width {z p a b u v w : ℝ}
    (first : |z - (a + p * u)| ≤ w)
    (second : |z - (b + p * v)| ≤ w) :
    |(u - v) * p - (b - a)| ≤ 2 * w := by
  have h := abs_sub (z - (b+p*v)) (z - (a+p*u))
  rw [show z - (b+p*v) - (z - (a+p*u)) = (u-v)*p - (b-a) by ring] at h
  linarith

/-- The common entry p is the affine function t + m * x of the
simple hidden parameter x, with |m| bounded below by a word scale. -/
theorem solve_tail {x t m a b u v w z : ℝ}
    (cross : u ≠ v) (nz : m ≠ 0)
    (first : |z - (a + (t + m*x) * u)| ≤ w)
    (second : |z - (b + (t + m*x) * v)| ≤ w) :
    |x - ((b-a)/(u-v)-t)/m| ≤ 2*w / (|u-v| * |m|) := by
  have diff := sub_ne_zero.mpr cross
  rw [le_div_iff₀ (mul_pos (abs_pos.mpr diff) (abs_pos.mpr nz)),
    ← abs_mul, ← abs_mul]
  have eq : (x - ((b-a)/(u-v)-t)/m) * ((u-v)*m) =
      (u-v) * (t+m*x) - (b-a) := by
    field_simp
    ring
  rw [eq]
  exact tube_width first second

variable {T R : Type*} [MeasurableSpace T] (ν : Measure T)

def Crossed (E : Set (T × R)) (good : Set T) (X : T → ℝ)
    (r : R) (radius : ℝ) : Prop :=
  ∃ t m a b u v w : ℝ, u ≠ v ∧ m ≠ 0 ∧ 2*w / (|u-v| * |m|) ≤ radius ∧
    ∀ x, (x,r) ∈ E → x ∈ good ∧ ∃ z : ℝ,
       |z - (a + (t + m*X x)*u)| ≤ w ∧ |z - (b + (t + m*X x)*v)| ≤ w

theorem frozen_crossing {E : Set (T × R)} {good : Set T} {X : T → ℝ}
    {radius : ℝ} {mass : ℝ≥0∞}
    (escape : ∀ y, ν {x | x ∈ good ∧ |X x - y| ≤ radius} ≤ mass)
    (tubes : ∀ r : R, Crossed E good X r radius) (r : R) :
    ν ((fun x => (x,r)) ⁻¹' E) ≤ mass := by
  obtain ⟨t, m, a, b, u, v, w, cross, nz, short, hit⟩ := tubes r
  apply le_trans _ (escape (((b-a)/(u-v)-t)/m))
  apply measure_mono
  intro x hx
  obtain ⟨g, z, first, second⟩ := hit x hx
  exact ⟨g, (solve_tail cross nz first second).trans short⟩

end FlagRecovery.Posterior
