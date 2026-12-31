import HingeCap

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Walk

variable {S I : Type*} [Fintype I] {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    (w : Walk P H M D J)

def band (H : S → ℝ) (u z : ℝ) (s : S) := if u ≤ H s ∧ H s ≤ z then (1:ℝ) else 0

include w

/-- The expected number of visits before killing, simultaneously uniform in
    horizon, starting height and a closed target interval. The factors record
    the interval width and the smaller of the starting and target heights. -/
theorem green_band {b : ℕ} {v u z : ℝ}
    (var : ∀ t, v ≤ P.atTime (fun x => (M x - M t)^2) b t)
    (hu : 0 ≤ u) (huz : u ≤ z) (n : ℕ) (s : S) (hs : 0 < H s) :
    v * P.killed H (band H u z) n s ≤
      (b:ℝ) * (2*(z-u + 2*(D + (b:ℝ)*J))) *
        min (M s + margin b D J) (z + D + (b:ℝ)*J + margin b D J) := by
  let T := z + D + (b:ℝ)*J
  let L := z-u + 2*(D + (b:ℝ)*J)
  have hD := w.D0
  have hJ := w.J0
  have hL : 0 ≤ L := by
    have : 0 ≤ z-u := sub_nonneg.mpr huz
    unfold L
    positivity
  have hT : 0 ≤ T + margin b D J := by
    have : 0 ≤ z := hu.trans huz
    unfold T margin
    positivity
  have drift (t : S) (_ : 0 < H t) : v * band H u z t ≤
      P.step (P.pot (green M T L) b) t - P.pot (green M T L) b t := by
    apply w.green_drift hL (var t) (u ≤ H t ∧ H t ≤ z)
    rintro ⟨ht,ht'⟩
    obtain ⟨h1,h2⟩ := abs_le.mp (w.correct t)
    unfold L T
    constructor <;> linarith
  have start := w.valid_start s hs
  have h := P.killed_bound H (fun t => v * band H u z t) (P.pot (green M T L) b)
    ((b:ℝ) * hinge L (T + margin b D J)) (fun t => -(D+J) ≤ M t)
    (w.green_cap hL T b) w.valid_next drift n s start
  rw [P.killed_smul] at h
  exact h.trans (w.green_budget hL b hT s start)

end Walk
end FlagRecovery.Barrier
