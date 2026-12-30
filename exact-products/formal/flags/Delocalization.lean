import WindowPower

/-!
Uniform power decay for real martingale small balls. A deterministic
jump bound is unnecessary. The truncation level L may be as large
as the target radius, and may differ from one walk to the next.
-/

noncomputable section
namespace FlagRecovery.SmallBall
open MeasureTheory Set

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {a V L R : ℝ}

namespace Walk
variable (p : Walk μ X a V L)
include p

theorem iterate (s : Parameters a V) (ha : 0 < a) (hv : 0 < V)
    (l : 0 ≤ L) (r : 1 ≤ R) (b : L ≤ R) (k n : ℕ)
    (t : (s.H+1)*R^2*s.base^k ≤ n) :
    Cover μ (X n) R (factor s.C ^ k * μ.real univ) := by
  induction k generalizing n R with
  | zero =>
    intro y
    rw [pow_zero, one_mul]
    exact measureReal_mono (subset_univ _)
  | succ k ih =>
    let h := ⌈s.H*R^2⌉₊
    obtain ⟨h₁,h₂⟩ := duration s.time r
    have rp : 0 < R := by linarith
    have z := s.budget R k
    have h₃ : (h:ℝ) + (s.H+1)*(8*s.C*R)^2*s.base^k ≤ n :=
      (add_le_add_left h₂ _).trans (z.trans t)
    have p₁ := s.time
    have p₂ := s.large
    have h₄ : h ≤ n := by
      have hn : (h:ℝ) ≤ n := le_trans (le_add_of_nonneg_right (by positivity)) h₃
      exact_mod_cast hn
    have h₅ : (s.H+1)*(8*s.C*R)^2*s.base^k ≤ ((n-h:ℕ):ℝ) := by
      rw [Nat.cast_sub h₄]
      linarith only [h₃]
    have w : R ≤ 8*s.C*R :=
      le_mul_of_one_le_left rp.le (by linarith only [s.positive])
    have u := ih (r.trans w) (b.trans w) (n-h) h₅
    have g := p.step s ha hv l r b (n-h) h h₁ h₂
      (mul_nonneg (pow_nonneg s.shrink.1.le k) measureReal_nonneg) u
    rw [Nat.sub_add_cancel h₄] at g
    rw [pow_succ', mul_assoc]
    exact g

theorem power (s : Parameters a V) (ha : 0 < a) (hv : 0 < V)
    (l : 0 ≤ L) (r : 1 ≤ R) (b : L ≤ R) (n : ℕ) (hn : 0 < n) (y : ℝ) :
    μ.real {x | |X n x - y| ≤ R} ≤
      (s.base*(s.H+1)*R^2/n)^s.exponent * μ.real univ := by
  have t := s.time
  have rp : 0 < R := by linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have g := measureReal_mono (μ := μ) (subset_univ {x | |X n x - y| ≤ R})
  have z := s.large
  by_cases u : 0 < μ.real univ
  · rw [← div_le_iff₀ u, mul_assoc s.base]
    apply s.power (by positivity) np ((div_le_one u).mpr g)
    intro k hk
    rw [div_le_iff₀ u]
    exact p.iterate s ha hv l r b k n hk y
  · rw [show μ.real univ = 0 from le_antisymm (not_lt.mp u) measureReal_nonneg, mul_zero]
    exact g.trans (not_lt.mp u)

end Walk

universe u

/-- Constants depend only on a,V. In particular they work simultaneously
for all starting laws and all possible window radii and truncations. -/
theorem delocalization {a V : ℝ} (ha : 0 < a) (hv : 0 < V) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
        {X : ℕ → Ω → ℝ} {L R : ℝ}, Walk μ X a V L →
        0 ≤ L → 1 ≤ R → L ≤ R → ∀ n : ℕ, 0 < n → ∀ y : ℝ,
          μ.real {x | |X n x-y| ≤ R} ≤ (K*R^2/n)^γ * μ.real univ := by
  let s := choose ha hv
  have g := s.large
  have t := s.time
  refine ⟨s.base*(s.H+1), s.exponent, by positivity, s.exponent_pos, ?_⟩
  intro Ω m μ hp X L R p l r b n hn y
  exact p.power s ha hv l r b n hn y

end FlagRecovery.SmallBall
