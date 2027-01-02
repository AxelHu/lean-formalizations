import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace FlatJets.Pulses

/-- t = base + level + tail. The new correction is allowed to vary with
    the name. Earlier translations are fixed on the larger cylinder. -/
def Coded (base off w : ℝ) (t level x : ℝ) : Prop :=
  base + level ≤ t ∧ t ≤ base + level + w ∧ |t - level - off - x| ≤ w

lemma bounds {b a w t l x : ℝ} (h : Coded b a w t l x) :
    b - a - w ≤ x ∧ x ≤ b - a + 2*w := by
  obtain ⟨hi, hj, he⟩ := h
  obtain ⟨hp, hq⟩ := abs_le.mp he
  constructor <;> linarith

/-- Collapsing a whole prefix, with two errors from later perturbations. -/
theorem diameter {b a w t l x u m y : ℝ} (h : Coded b a w t l x) (g : Coded b a w u m y) :
    |x - y| ≤ 3 * w := by
  obtain ⟨hx, hx'⟩ := bounds h
  obtain ⟨hy, hy'⟩ := bounds g
  rw [abs_le]
  constructor <;> linarith

/-- If one block omits s levels of subdivision and q other blocks are
    retained in full, the (q+1)-cost gains the reciprocal of 2^s. -/
theorem product_cost (v s q : ℕ) :
    (2:ℝ)^v * ((2:ℝ)^(v+s))^q * (1 / ((2:ℝ)^(v+s)))^(q+1) = 1 / (2:ℝ)^s := by
  rw [div_pow, one_pow, pow_succ]
  field_simp
  rw [pow_add]

end FlatJets.Pulses
