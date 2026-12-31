import Hinge
import StartingHeight

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Walk

variable {S I : Type*} [Fintype I] {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    (w : Walk P H M D J)

def green (M : S → ℝ) (T L : ℝ) (s : S) := hinge L (T - M s)

include w

theorem green_support {L : ℝ} (hl : 0 ≤ L) (T a : ℝ) (n : ℕ) (s : S) :
    hinge L (T-a) + 2*slope L (T-a) * (a - M s) ≤ P.atTime (green M T L) n s := by
  have h := w.time_band
    (f := fun t => hinge L (T-a) + 2*slope L (T-a) * (a - M t))
    (g := green M T L) s n (fun t _ => by
      have ht := hinge_tangent hl (T-a) (T-M t)
      rw [show T-M t-(T-a) = a-M t by ring] at ht
      exact ht)
  simp only [P.time_add, P.time_const, P.time_smul, P.time_sub, w.centre] at h
  exact h

theorem green_gain {b : ℕ} {s : S} {v T L : ℝ}
    (var : v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hs : (b:ℝ)*J ≤ T - M s) (ht : T - M s + (b:ℝ)*J ≤ L) :
    v ≤ P.atTime (green M T L) b s - green M T L s := by
  have j := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) w.J0
  have h := w.time_band
    (f := fun t => (T-M s)^2 + 2*(T-M s) * (M s - M t) + (M t - M s)^2)
    (g := green M T L) s b (fun t h => by
      obtain ⟨h1,h2⟩ := abs_le.mp h
      unfold green
      rw [hinge_square (by linarith) (by linarith)]
      exact le_of_eq (by ring))
  simp only [P.time_add, P.time_const, P.time_smul, P.time_sub, w.centre,
    sub_self, mul_zero, add_zero] at h
  change v ≤ P.atTime (green M T L) b s - hinge L (T-M s)
  rw [hinge_square (by linarith) (by linarith)]
  linarith

theorem green_drift {b : ℕ} {s : S} {v T L : ℝ} (hl : 0 ≤ L)
    (var : v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (p : Prop) [Decidable p]
    (inside : p → (b:ℝ)*J ≤ T - M s ∧ T - M s + (b:ℝ)*J ≤ L) :
    v * (if p then 1 else 0) ≤
      P.step (P.pot (green M T L) b) s - P.pot (green M T L) b s := by
  rw [P.pot_diff]
  split
  next hp =>
    rw [mul_one]
    exact w.green_gain var (inside hp).1 (inside hp).2
  next =>
    rw [mul_zero, sub_nonneg]
    simpa only [sub_self, mul_zero, add_zero, green] using
      w.green_support hl T (M s) b s

end Walk
end FlagRecovery.Barrier
