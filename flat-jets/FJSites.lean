import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace FlatJets.Sites

/-- Phase units here are 1/32 of the period. -/
def Target (t : ℤ) := t = 0 ∨ t = 4 ∨ t = 12
def Safe (t : ℤ) := t = 2 ∨ t = 8

def Free (b : ℝ) (t : ℤ) : Prop :=
  ∀ z : ℤ, Target z → ∀ a : ℤ, (1 : ℝ) ≤ |b - ((t + z + 32*a : ℤ) : ℝ)|

lemma fails {b : ℝ} {t : ℤ} (h : ¬ Free b t) :
    ∃ z : ℤ, Target z ∧ ∃ a : ℤ, |b - ((t + z + 32*a : ℤ) : ℝ)| < 1 := by
  unfold Free at h
  push Not at h
  exact h

lemma near {b : ℝ} {x y : ℤ} (hx : |b - (x : ℝ)| < 1) (hy : |b - (y : ℝ)| < 1) :
    -2 < x - y ∧ x - y < 2 := by
  obtain ⟨hx₁, hx₂⟩ := abs_lt.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy
  have h1 : (-2 : ℝ) < (x : ℝ) - y := by linarith
  have h2 : (x : ℝ) - y < 2 := by linarith
  exact_mod_cast And.intro h1 h2

theorem target_choice (b : ℝ) : ∃ t, Target t ∧ Free b t := by
  by_contra! h
  obtain ⟨x, hx, a, ha⟩ := fails (h 0 (by simp [Target]))
  obtain ⟨y, hy, c, hc⟩ := fails (h 4 (by simp [Target]))
  obtain ⟨z, hz, d, hd⟩ := fails (h 12 (by simp [Target]))
  have hu := near ha hc
  have hv := near ha hd
  unfold Target at hx hy hz
  omega

theorem safe_choice (b : ℝ) : ∃ t, Safe t ∧ Free b t := by
  by_contra! h
  obtain ⟨x, hx, a, ha⟩ := fails (h 2 (by simp [Safe]))
  obtain ⟨y, hy, c, hc⟩ := fails (h 8 (by simp [Safe]))
  have hu := near ha hc
  unfold Target at hx hy
  omega

lemma safe_distance {t z : ℤ} (ht : Safe t) (hz : Target z) (a : ℤ) :
    (2 : ℝ) ≤ |(t : ℝ) - ((z + 32*a : ℤ) : ℝ)| := by
  unfold Safe at ht
  unfold Target at hz
  have hd : 2 ≤ t - (z + 32*a) ∨ 2 ≤ -(t - (z + 32*a)) := by omega
  rw [le_abs]
  exact_mod_cast hd

end FlatJets.Sites
