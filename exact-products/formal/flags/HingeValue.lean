import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The sharp moment envelope of the truncated quadratic. The argument
s is the squared mean. The variance parameter w may be zero. -/

noncomputable section
namespace FlagRecovery.Hinge

def disc (h w s : ℝ) := Real.sqrt ((h-s-w)^2 + 4*h*w)
def value (h w s : ℝ) := (h-s-w+disc h w s)/2

variable {h w s : ℝ}

theorem square (hh : 0 < h) (hw : 0 ≤ w) (s : ℝ) :
    disc h w s ^ 2 = (h-s-w)^2 + 4*h*w := by
  unfold disc
  exact Real.sq_sqrt (by positivity)

theorem bound (hh : 0 < h) (hw : 0 ≤ w) (s : ℝ) :
    |h-s-w| ≤ disc h w s := by
  have f : 0 ≤ disc h w s := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ (abs_nonneg _) f, sq_abs, square hh hw]
  exact le_add_of_nonneg_right (by positivity)

theorem nonneg (hh : 0 < h) (hw : 0 ≤ w) (s : ℝ) : 0 ≤ value h w s := by
  unfold value
  linarith only [(abs_le.mp (bound hh hw s)).1]

theorem low (hh : 0 < h) (hw : 0 ≤ w) (s : ℝ) : h-s-w ≤ value h w s := by
  unfold value
  linarith only [(abs_le.mp (bound hh hw s)).2]

theorem equation (hh : 0 < h) (hw : 0 ≤ w) (s : ℝ) :
    value h w s * (value h w s - (h-s-w)) = h*w := by
  unfold value
  linarith only [square hh hw s]

theorem upper (hh : 0 < h) (hw : 0 ≤ w) {r : ℝ}
    (ineq : r * (r - (h-s-w)) ≤ h*w) : r ≤ value h w s := by
  by_contra! bad
  have pos := mul_pos (sub_pos.mpr bad)
    (show 0 < r + (value h w s - (h-s-w)) by
      linarith only [bad,nonneg hh hw s,low hh hw s])
  linarith only [pos,equation hh hw s,ineq]

/-- Convexity expressed by a global affine support through each s. -/
theorem support (hh : 0 < h) (hw : 0 ≤ w) (s : ℝ) :
    ∃ a b : ℝ, value h w s = a*s+b ∧ ∀ t, a*t+b ≤ value h w t := by
  let u := disc h w s
  have nn : 0 ≤ u := Real.sqrt_nonneg _
  rcases nn.eq_or_lt with zero|pos
  · refine ⟨-1/2,(h-w)/2,?_,?_⟩
    · unfold value
      change 0 = disc h w s at zero
      rw [← zero]
      ring
    intro t
    unfold value
    linarith only [show 0 ≤ disc h w t from Real.sqrt_nonneg _]
  let a := (-1-(h-s-w)/u)/2
  refine ⟨a, value h w s-a*s, by ring, ?_⟩
  intro t
  have geom : (h-s-w)*(h-t-w)+4*h*w ≤ u * disc h w t := by
    have f : 0 ≤ u * disc h w t := mul_nonneg nn (Real.sqrt_nonneg _)
    apply le_of_sq_le_sq _ f
    rw [mul_pow, show u^2 = _ from square hh hw s, square hh hw t]
    linarith only [show 0 ≤ 4*h*w*(s-t)^2 by positivity]
  unfold a value
  have es : disc h w s = u := rfl
  rw [es]
  field_simp
  linarith only [geom, show u^2 = _ from square hh hw s]

end FlagRecovery.Hinge
