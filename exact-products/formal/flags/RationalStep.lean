import WeightedError

/-! Average the exact remainder, then move the time parameter forward. -/

noncomputable section
namespace FlagRecovery.SmallBall
open MeasureTheory Set

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {a V L R : ℝ}

open FlagRecovery.Barrier

namespace Walk
variable (p : Walk μ X a V L)
include p

def scale (V a s : ℝ) := ((s+3*V)/(s+3*V+3*V)) ^ (a/(6*V))

theorem rational (ha : 0 < a) (v : a ≤ V) {s : ℝ} (p₀ : 1 ≤ s)
    (time : 64*V ≤ s) (cap : 32*L^2 ≤ s) (i : ℕ) :
    (∫ x, weight s (X (i+1) x) ∂μ) ≤ scale V a s *
      (∫ x, weight (s+3*V) (X i x) ∂μ) := by
  have vp := ha.trans_le v
  have sp : 0 < s := by linarith
  have q : 1 ≤ s+3*V := by linarith
  obtain ⟨mf,mg,mh⟩ := readable s (p.seen i)
  have gb : ∀ x, 0 ≤ upper s (X i x) ∧ upper s (X i x) ≤ 3 :=
    fun x => ⟨(bounds p₀ _).2.2.2.1, (bounds p₀ _).2.2.2.2.1⟩
  have hb : ∀ x, 0 ≤ lower s (X i x) ∧ lower s (X i x) ≤ 1 :=
    fun x => (bounds p₀ _).2.2.2.2.2
  have j := (p.seen i).mono (p.sub i) le_rfl
  have old := Barrier.integrable (μ := μ) p₀ j
  have post := Barrier.integrable (μ := μ) q j
  have new := Barrier.integrable (μ := μ) p₀ ((p.seen (i+1)).mono (p.sub _) le_rfl)
  have j₁ := p.pair i 1 mf (fun x => (bounds p₀ (X i x)).2.2.1)
  have j₂ := product (p.sub _) mg gb (p.square i)
  have j₃ := product (p.sub _) mh hb (p.capped i)
  have u := product (p.sub _) mg gb (integrable_const (μ := μ) V)
  have w := product (p.sub _) mh hb (integrable_const (μ := μ) a)
  have mart := Occupation.mean_zero (p.sub _) _ _ mf (p.first i) j₁ (p.mart i)
  have up := weighted (p.sub i) mg gb (p.square i) (integrable_const V)
    (by rw [condExp_const (p.sub i)]; exact p.high i)
  have lo := weighted (p.sub i) mh hb (integrable_const a) (p.capped i)
    (by rw [condExp_const (p.sub i)]; exact p.low i)
  have t := integral_mono new (((old.sub j₁).add j₂).sub j₃) (by
    intro x
    have e := control sp cap (X i x) (diff X i 1 x)
    rw [show X i x + diff X i 1 x = X (i+1) x by
      simp [diff]] at e
    exact e)
  have g := integral_mono ((old.add u).sub w) (post.const_mul (scale V a s)) (by
    intro x
    refine (decrease sp time ha v (X i x)).trans ?_
    exact mul_le_mul_of_nonneg_right (decay sp ha vp) (bounds q _).1)
  erw [integral_sub ((old.sub j₁).add j₂) j₃, integral_add (old.sub j₁) j₂,
    integral_sub old j₁] at t
  erw [integral_sub (old.add u) w, integral_add old u] at g
  rw [integral_const_mul] at g
  simp only [Pi.mul_apply] at t g
  linarith only [t,g,mart,up,lo]

end Walk
end FlagRecovery.SmallBall
