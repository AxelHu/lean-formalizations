import TruncatedMoment

/-! The comparison of two logs may use an offset known at a first
prefix and a bounded coboundary. Use the fixed block moment conditions
of the occupation estimate, with the additional filtration property. -/

noncomputable section
namespace FlagRecovery.SmallBall
open MeasureTheory Set Occupation

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v C B L R : ℝ} {l : ℕ}

def segment (p : Blocks μ X l v C B) (nested : Monotone p.past)
    (wide : 2*C ≤ v*L^2) (pos : 0 < L) (i : ℕ) :
    Walk μ (fun k => X (i+k*l)) (v/2) (C+1) L := by
  let Y := fun k => X (i+k*l)
  have eq : ∀ k, diff Y k 1 = X (i+k*l+l)-X (i+k*l) := by
    intro k
    simp [diff, Y, add_mul, add_assoc]
  refine { past := fun k => p.past (i+k*l)
           sub := fun _ => p.sub _
           mono := fun _ _ h => nested (by gcongr)
           seen := fun _ => p.seen _
           first := ?_
           square := ?_
           mart := ?_
           low := ?_
           high := ?_ }
  · intro k
    rw [eq k]
    exact (p.integrable _).sub (p.integrable _)
  · intro k
    rw [eq k]
    exact p.square _
  · intro k
    rw [eq k]
    exact p.mart _
  · intro k
    rw [eq k]
    exact fourth_to_cap wide pos ((p.measurable _).sub (p.measurable _))
      (p.square _) (p.fourth _) (p.variance _) (p.upper _)
  · intro k
    rw [eq k]
    exact fourth_to_square (p.sub _) (p.square _) (p.fourth _) (p.upper _)

/-- A centre chosen at or before the first prefix, followed by n blocks.
An incomplete block can be put before i. The deviation need only be
bounded almost surely, with no independence or predictability. -/
theorem crossing (p : Blocks μ X l v C B) (nested : Monotone p.past)
    (wide : 2*C ≤ v*L^2) (pos : 0 < L) (v₀ : 0 < v) (c₀ : 0 ≤ C)
    (i n : ℕ) (hn : 0 < n) {S : Set Ω} (hs : MeasurableSet[p.past i] S)
    {Z Y : Ω → ℝ} (hz : Measurable[p.past i] Z)
    {e : ℝ} (bound : ∀ᵐ x ∂μ, |Y x - X (i+n*l) x| ≤ e)
    (r : 1 ≤ R+e) (b : L ≤ R+e) :
    let s := choose (show 0 < v/2 by positivity) (show 0 < C+1 by positivity)
    μ.real (S ∩ {x | |Y x-Z x| ≤ R}) ≤
      (s.base*(s.H+1)*(R+e)^2/n)^s.exponent * μ.real S := by
  have hz' : Measurable[(segment p nested wide pos i).past 0] Z := by
    change Measurable[p.past (i+0*l)] Z
    rw [zero_mul, add_zero]
    exact hz
  have hs' : MeasurableSet[(segment p nested wide pos i).past 0] S := by
    change MeasurableSet[p.past (i+0*l)] S
    rw [zero_mul, add_zero]
    exact hs
  have g := (segment p nested wide pos i).conditional
    (by positivity) (by positivity) pos.le r b 0 n hn hs' hz'
  rw [zero_add] at g
  refine le_trans ?_ g
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [bound] with x hx
  intro h
  refine ⟨h.1, ?_⟩
  change |X (i+n*l) x-Z x| ≤ R+e
  have t := abs_sub_le (X (i+n*l) x) (Y x) (Z x)
  rw [abs_sub_comm (X (i+n*l) x) (Y x)] at t
  linarith only [t,hx,show |Y x-Z x| ≤ R from h.2]

end FlagRecovery.SmallBall
