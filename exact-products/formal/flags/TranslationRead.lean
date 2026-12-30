import GuardHeight
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The primary branch need not carry the physical embedding as an atom.
A score comes from a single nonzero entry of a relative translation.
Follow that entry through cancellation and the shared guard.
-/

noncomputable section
namespace FlagRecovery.Block.Places
open MeasureTheory Set Filter Real

variable {G I V E : Type*} [Group G] [MeasurableSpace V] [MetricSpace E]
  {s : Places G I V}

/-- Logarithms in this part are natural. For base two, use
'gap * log 2' and the corresponding log norms throughout. -/
structure Branch (s : Places G I V) (E : Type*) [MetricSpace E] where
  whereReal : Set V
  measurable : MeasurableSet whereReal
  size : s.mass.real whereReal = 1
  act : V → G → E → E
  law : ∀ᵐ v ∂s.mass, v ∈ whereReal →
    ∀ a b : G, ∀ u, act v (a*b) u = act v a (act v b u)

variable (r : Branch s E)

structure Entry (g : G) (k : ℝ) where
  score : V → ℝ
  integrable : Integrable score s.mass
  upper : ∀ᵐ v ∂s.mass, max (score v) 0 ≤ max ((s.frame v).norm.log g) 0
  arithmetic : -k * (1 + ∫ v, max (score v) 0 ∂s.mass) ≤
    ∫ v, score v ∂s.mass
  below : ∀ᵐ v ∂s.mass, v ∈ r.whereReal → ∀ u, exp (score v) ≤ dist (r.act v g u) u

/-- Shrink any pair of continuations by first using a common
nonexpanding connector, then the uniform contraction of the guard. -/
structure Guard (b z t : G) (gap : ℝ) where
  origin : E
  scale : ℝ
  diameter : ℝ
  scale_nn : 0 ≤ scale
  attenuation : scale * diameter ≤ exp (-gap)
  bounded : ∀ᵐ v ∂s.mass, v ∈ r.whereReal →
    dist (r.act v z origin) (r.act v t origin) ≤ diameter
  lip : ∀ᵐ v ∂s.mass, v ∈ r.whereReal → ∀ u w,
    dist (r.act v b u) (r.act v b w) ≤ scale * dist u w

variable {x y b z t : G} {k gap : ℝ}

theorem cancel_guard (same : x * b * z = y * b * t) :
    x⁻¹ * y * (b*t) = b*z := by
  calc
    _ = x⁻¹ * (y * b * t) := by simp only [mul_assoc]
    _ = b*z := by rw [← same, mul_assoc x, inv_mul_cancel_left]

theorem shrink_guard (same : x * b * z = y * b * t)
    (boundary : Guard r b z t gap) (e : Entry r (x⁻¹*y) k) :
    ∀ᵐ v ∂s.mass, v ∈ r.whereReal → e.score v ≤ -gap := by
  filter_upwards [r.law, boundary.bounded, boundary.lip, e.below] with v law bd lip lo
  intro hv
  have act := law hv
  apply Real.exp_le_exp.mp
  have h := lo hv (r.act v (b*t) boundary.origin)
  rw [← act, cancel_guard same, act b, act b] at h
  exact h.trans ((lip hv _ _).trans ((mul_le_mul_of_nonneg_left
    (bd hv) boundary.scale_nn).trans boundary.attenuation))

/-- Translate recovery from the exact affine product, conditional
on the linear part. Interfaces: a linear collision gives an entry,
the real branch is contracting and all candidates pass the cost test. -/
theorem read_translation {L : Type*} {linear : G → L}
    (detect : ∀ a c, linear a = linear c → a ≠ c → Nonempty (Entry r (a⁻¹*c) k))
    (agree : linear x = linear y)
    (same : x * b * z = y * b * t) (boundary : Guard r b z t gap)
    {c : ℝ} (kp : 0 ≤ k)
    (first : s.cost x (b*z) ≤ c) (second : s.cost y (b*t) ≤ c)
    (long : (k+1) * (1 + (s.degree+2)*(s.base+c+c)) < gap) : x = y := by
  refine s.unique same kp first second long ?_
  intro ne
  obtain ⟨e⟩ := detect x y agree ne
  exact ⟨⟨r.whereReal, r.measurable, r.size, e.score, e.integrable,
    e.upper, e.arithmetic, shrink_guard r same boundary e⟩⟩

end FlagRecovery.Block.Places
