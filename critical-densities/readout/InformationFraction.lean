import ChannelEstimates
import Likelihood
import RayleighMoments

/-! ### ReadFraction -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! From a comparison of raw moments to the information in a direction.
No invertibility assumption is made on the limiting covariance. -/

open Real MeasureTheory Filter Topology

variable {α β : Type*} [Fintype α] [Fintype β]

namespace Channel

theorem shift (c : Channel α β) (u t : α → ℝ) (d : ℝ) :
    c.draw (fun i => t i ^ 2 + d * (1-u i)) =
      c.draw (fun i => t i ^ 2) + d * (1-c.draw u) := by
  unfold draw
  simp only [Law.add, Law.scale, Law.sub, Law.const]

theorem recover_second (c : Channel α β) (u t x : α → ℝ) (d : ℝ) :
    c.draw (fun i => t i ^ 2) = c.draw (fun i => x i ^ 2) -
      c.draw (fun i => x i ^ 2 - (t i ^ 2 + d * (1-u i))) - d * (1-c.draw u) := by
  have hs : c.draw (fun i => x i ^ 2 - (t i ^ 2 + d * (1-u i))) =
      c.draw (fun i => x i ^ 2) - c.draw (fun i => t i ^ 2 + d * (1-u i)) := by
    unfold draw
    simp only [Law.sub]
  rw [hs, c.shift]
  ring

variable {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]

/-- The raw moment comparison uses the ray length squared, 1-u, and the
variance per unit time d. Error control is on the signed first moment
and the unconditional second moment. Any extra variance from the
unobserved continuation cancels before taking the limit. -/
theorem variance_loss (c : ∀ n, Channel (A n) (B n)) (x t u : ∀ n, A n → ℝ)
    (e : ℕ → ℝ) (C J d extra : ℝ)
    (hc : ∀ n, (c n).drift (x n) (t n) (e n))
    (he : Tendsto e atTop (𝓝 0))
    (h4 : ∀ n, (c n).draw (fun i => x n i ^ 4 + t n i ^ 4) ≤ C)
    (hh : Tendsto (fun n => (c n).twins (t n)) atTop (𝓝 0))
    (hx : Tendsto (fun n => (c n).draw (fun i => x n i ^ 2)) atTop (𝓝 (J + extra)))
    (hu : Tendsto (fun n => (c n).draw (u n)) atTop (𝓝 (1/2)))
    (h2 : Tendsto (fun n => (c n).draw fun i =>
          x n i ^ 2 - (t n i ^ 2 + d * (1-u n i))) atTop (𝓝 extra)) :
    Tendsto (fun n => (c n).info (x n)) atTop (𝓝 (J - d/2)) := by
  refine information_limit c x t e C _ hc he h4 hh ?_
  have hcc := (hx.sub h2).sub ((hu.const_sub 1).const_mul d)
  rw [show J + extra - extra - d * (1 - 1/2) = J - d/2 by ring] at hcc
  simp_rw [fun n => (c n).recover_second (u n) (t n) (x n) d]
  exact hcc

end Channel

end CriticalReadout
end

/-! ### ReadExperiment -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! The finite channel theorem in one direction. Its inputs specify
the surviving endpoint through its tail and the uncorrelated noise
through mixed moments, and the required approximation errors explicitly. -/

open MeasureTheory Real Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R G : Ω → ℝ} {v : ℝ}

def remaining (μ : Measure Ω) (R G : Ω → ℝ) (a : ℝ) :=
  ∫ ω, (population 0 1 a R G ω - target 0 1 a) ^ 2 ∂μ

def retained (J a : ℝ) := J / 2 + (π / 4 - 1/2) * a ^ 2

lemma remaining_formula (hr : Rayleigh μ R) (hg : OrthogonalNoise μ R G v)
    (a : ℝ) : remaining μ R G a = v + (2 - π / 2) * a ^ 2 := by
  simpa only [one_pow, one_mul] using hg.residual hr 0 1 a

lemma retained_normal (a : ℝ) : retained (a ^ 2) a = (π / 4) * a ^ 2 := by
  unfold retained
  ring

lemma retained_tangent (J : ℝ) : retained J 0 = J / 2 := by
  unfold retained
  ring

namespace Channel

variable {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]

/-- At zero, z is the likelihood ratio of a hidden state, x its score,
t the proposed conditional mean and u the normalized record time. -/
theorem directional_limit (c : ∀ n, Channel (A n) (B n)) (z : ∀ n, A n → ℝ → ℝ)
    (x t u : ∀ n, A n → ℝ) (e : ℕ → ℝ) (C J a extra : ℝ)
    (hr : Rayleigh μ R) (hg : OrthogonalNoise μ R G (J-a^2))
    (hz : ∀ n i, z n i 0 = 1)
    (hd : ∀ n i, HasDerivAt (z n i) (x n i) 0)
    (hc : ∀ n, (c n).drift (x n) (t n) (e n))
    (he : Tendsto e atTop (𝓝 0))
    (h4 : ∀ n, (c n).draw (fun i => x n i ^ 4 + t n i ^ 4) ≤ C)
    (hh : Tendsto (fun n => (c n).twins (t n)) atTop (𝓝 0))
    (hx : Tendsto (fun n => (c n).draw (fun i => x n i ^ 2)) atTop (𝓝 (J + extra)))
    (hu : Tendsto (fun n => (c n).draw (u n)) atTop (𝓝 (1/2)))
    (h2 : Tendsto (fun n => (c n).draw fun i =>
       x n i ^ 2 - (t n i ^ 2 + remaining μ R G a * (1-u n i))) atTop (𝓝 extra)) :
    Tendsto (fun n => (c n).fisher (z n)) atTop (𝓝 (retained J a)) := by
  have h := variance_loss c x t u e C J (remaining μ R G a) extra hc he h4 hh hx hu h2
  have hcst : J - remaining μ R G a / 2 = retained J a := by
    rw [remaining_formula hr hg]
    unfold retained
    ring
  rw [hcst] at h
  simp_rw [fun n => (c n).fisher_score (z n) (x n) (hz n) (hd n)]
  exact h

end Channel

end CriticalReadout
end
