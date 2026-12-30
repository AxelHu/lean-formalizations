import AverageBound
import Sampling
import SamplingRate
import GridWitness

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


open Real Resolution

/-- The distance is local, for instance Euclidean distance normalized by
the side of Q. We only use diameter and Lipschitz inequalities. -/
structure Regular (G : Grid α) (μ : Measure α) (E : Set α) (n : ℕ)
    (Q : Set α) (δ C β H τ : ℝ) (l₀ : ℕ) where
  u : α → ℝ
  d : α → α → ℝ
  integ : IntegrableOn u Q μ
  bounded : ∀ x ∈ Q, u x ∈ Set.Icc (0:ℝ) 1
  vanish : ∀ᵐ x ∂μ, x ∈ Q ∩ E → u x = 0
  mean : δ * μ.real Q ≤ ∫ x in Q, u x ∂μ
  small : ∀ m : ℕ, ∀ A ∈ G.sub (n+m) Q, ∀ x ∈ A, ∀ y ∈ A,
    d x y ≤ H * exp (-(m*τ))
  smooth : ∀ l : ℕ, l₀ ≤ l → ∃ v : α → ℝ, IntegrableOn v Q μ ∧
    (∫ x in Q, |u x - v x| ∂μ) ≤ C * exp (-(l*β)) * μ.real Q ∧
    ∀ x ∈ Q, ∀ y ∈ Q, |v x - v y| ≤ C * exp (C*l) * d x y

namespace Regular
variable {δ C β H τ : ℝ} {l₀ : ℕ} (W : G.Regular μ E n Q δ C β H τ l₀)

theorem estimate (h : G.Valid μ) (hQ : Q ∈ G.levels n)
    (hc : 0 < C) (hb : 0 < β) (ht : 0 < τ) (hh : 0 < H) (m : ℕ) :
    (∫ x in Q, |G.project μ (n+m) W.u x - W.u x| ∂μ) ≤
      (4 * factor C β H l₀ / 2) * exp (-(m*rate C β τ)) * μ.real Q := by
  obtain ⟨l,hl,hs⟩ := Resolution.choose hc hb ht hh l₀ m
  obtain ⟨v,hv,ha,hb'⟩ := W.smooth l hl
  have ho (A : Set α) (ha : A ∈ G.sub (n+m) Q) (x : α) (hx : x ∈ A)
      (y : α) (hy : y ∈ A) :
      |v x - v y| ≤ C * exp (C*l) * (H * exp (-(m*τ))) := by
    have he := (mem_sub.mp ha).2
    exact (hb' _ (he hx) _ (he hy)).trans (mul_le_mul_of_nonneg_left
      (W.small m A ha x hx y hy) (by positivity))
  have hn := Nat.le_add_right n m
  have h₁ := sample_estimate h hQ hn W.integ hv ho
  have h₂ := error_bound h hQ hn W.integ (G.flat_sample (n+m) v)
  have h₃ := mul_le_mul_of_nonneg_right hs (h.pos n Q hQ).le
  linarith

def witness (h : G.Valid μ) (hQ : Q ∈ G.levels n)
    (hc : 0 < C) (hb : 0 < β) (ht : 0 < τ) (hh : 0 < H) :
    G.Witness μ E n Q δ (4 * factor C β H l₀) (rate C β τ) where
  u := W.u
  approx := fun m => G.project μ (n+m) W.u
  integ := W.integ
  bounded := W.bounded
  vanish := W.vanish
  mean := W.mean
  current m := G.flat_project μ (n+m) W.u
  approx_bound m _ hx :=
    project_unit h W.integ W.bounded hQ (Nat.le_add_right _ m) hx
  integrable m := (G.flat_project μ (n+m) W.u).integrable h hQ (Nat.le_add_right _ m)
  same m := project_integral h hQ (Nat.le_add_right _ m) W.integ
  rate := W.estimate h hQ hc hb ht hh

end Regular

end Grid
end FlagRecovery.Density
