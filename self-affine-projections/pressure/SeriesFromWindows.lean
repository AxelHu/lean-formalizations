import TerminalComparison
import RootConstruction

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {C R : Type*} [Fintype C] [NormedField R] [NormedAlgebra ℝ R]
  {d N m n j l k t u v : ℕ} {row : Fin d → Law C} {c : C} {L : Rates}
  {w : Stream C d → ℕ → ℕ → R} {I F : Stream C d → R}
  {z b : R} {J D e : ℝ}

variable {a : ℕ → R} {q : ℝ}

variable {p : Law C} {τ : Equiv.Perm (Fin d)}

/-- Each unnormalized mean is realized on an actual finite iid sample.
    Sizes of these auxiliary samples may depend on k. -/
def PieceSeries (p : Law C) (c : C) (L : Rates) (a : ℕ → R) :=
  ∀ k, ∃ (d N : ℕ) (w : Stream C d → ℕ → ℕ → R), k < N ∧
    Rule L (productLaw (homogeneous p d)) (symbols d (0+(k+1)) c) w 0 (k+1) ∧
    mean (productLaw (homogeneous p d)) (fun x => piece (w x) N 0 k) = a k

theorem window_cluster (ha : PieceSeries p c L a) :
    Series.Cluster a L.prefactor L.speed := by
  intro k
  obtain ⟨d,N,w,_,hw,he⟩ := ha k
  let P := productLaw (homogeneous p d)
  let f := fun x => piece (w x) N 0 k
  let v : R := if k = 0 then 1 else 0
  have eq : Series.centered a k = mean P (fun x => f x - v) := by
    change a k - v = _
    rw [← he]
    have e : mean P (fun x => f x - v) = mean P f - mean P (fun _ => v) := by
      simp only [mean, smul_sub, sum_sub_distrib]
    rw [e, mean_const]
  rw [eq]
  have hb := active_piece hw (symbols_independent _ _ _) N
  refine ((mean_norm P _).trans hb).trans_eq ?_
  rw [Rates.prefactor, Rates.speed, pow_succ, mul_pow]
  ring

theorem normalized_coeff (p : Law C) (hshift : Shift w n τ)
    (meanAt : ∀ k ≤ n, mean (productLaw (homogeneous p d))
      (fun x => piece (w x) (n+1) 0 k) = a k) (z : R) :
    Coefficients (homogeneous p d) z w (n+1) (Series.normalized a z) := by
  apply coeff_from_start p hshift
  intro k hk
  unfold scaledPiece Series.normalized
  rw [mean_mul, meanAt k hk]

structure Normalization (L : Rates) (a : ℕ → R) (J : ℝ) (z : R) : Prop where
  bound : ‖z‖ ≤ J
  nonzero : z ≠ 0
  root : Series.Root (Series.normalized a z) (J*L.prefactor) (J*L.speed)

omit [Fintype C] [NormedAlgebra ℝ R] in
theorem root_nonzero (h : Series.Root (Series.normalized a z) (J*L.prefactor) (J*L.speed)) :
    z ≠ 0 := by
  intro hz
  have zero : HasSum (Series.normalized a z) 0 := by
    unfold Series.normalized
    simp [hz]
  exact one_ne_zero (h.sum.unique zero)

theorem normalization [CompleteSpace R] (ha : PieceSeries p c L a)
    (hd : Series.Disk L.prefactor L.speed J) :
    ∃ z : R, Normalization L a J z := by
  obtain ⟨z,hz,hroot⟩ := Series.normalize hd (window_cluster ha)
  exact ⟨z,hz,root_nonzero hroot,hroot⟩

end Scan

end FlagRecovery.Pressure
