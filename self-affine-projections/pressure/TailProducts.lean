import CutDecomposition
import FromLeft
import PieceBounds

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {C R : Type*} [Fintype C] [NormedField R] [NormedAlgebra ℝ R]
  {d N m n j l k t u v : ℕ} {row : Fin d → Law C} {c : C} {L : Rates}
  {w : Stream C d → ℕ → ℕ → R} {I F : Stream C d → R}
  {z b : R} {J D e : ℝ}

def scaledPiece (z : R) (w : Stream C d → ℕ → ℕ → R) (N u k : ℕ) (x : Stream C d) :=
  z^(k+1) * piece (w x) N u k

def blockMean (row : Fin d → Law C) (z : R) (F : Stream C d → R)
    (w : Stream C d → ℕ → ℕ → R) (N n : ℕ) :=
  mean (productLaw row) (ending z F w (N-n) N)

omit [Fintype C] [NormedAlgebra ℝ R] in
theorem decompose_ending (h : n+1 ≤ N) (z : R)
    (F : Stream C d → R) (w : Stream C d → ℕ → ℕ → R) (x : Stream C d) :
    ending z F w (N-(n+1)) N x =
      ∑ k ∈ range (n+1), scaledPiece z w N (N-(n+1)) k x *
        ending z F w (N-(n-k)) N x := by
  rw [ending, Nat.sub_sub_self h, from_left _ N _ _ (by omega), mul_sum, sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [scaledPiece, ending, Nat.sub_sub_self (by omega : n-k ≤ N),
      show N-(n+1)+(k+1) = N-(n-k) by omega,
      show z^(n+1) = z^(k+1) * z^(n-k) by rw [← pow_add, show k+1+(n-k)=n+1 by omega]]
  ring

theorem mean_sum {Ω ι : Type*} [Fintype Ω] (P : Law Ω) (s : Finset ι) (f : ι → Ω → R) :
    mean P (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean P (f i) := by
  simp only [mean, smul_sum]
  rw [sum_comm]

theorem split_mean {f g : Stream C d → R} (row : Fin d → Law C)
    (hf : past v f) (hg : future v g) :
    mean (productLaw row) (fun x => f x * g x) =
      mean (productLaw row) f * mean (productLaw row) g := by
  rw [← preserve row v, ← preserve row v f, ← mean_mul_right]
  exact congrArg (mean (productLaw row)) (funext (separate row le_rfl hf hg))

omit [NormedAlgebra ℝ R] in
theorem scaled_past (hw : WindowLaw row L w c N) (huv : u+(k+1) = v) (hv : v ≤ N)
    (z : R) : past v (scaledPiece z w N u k) := by
  intro x y
  have h := inside_past (piece_inside (l := u) (n := k) hw (by omega)) huv.le x y
  exact congrArg (z^(k+1) * ·) h

/-- Keep the terminal dependence as a covariance. -/
def cov {Ω : Type*} [Fintype Ω] (P : Law Ω) (f g : Ω → R) :=
  mean P (fun x => f x * g x) - mean P f * mean P g

theorem cov_zero (hw : WindowLaw row L w c N) (z : R)
    (h : EndsAt I F N l D) (huv : u+(k+1) = v) (hv : v ≤ N-l) :
    cov (productLaw row) (scaledPiece z w N u k) (ending z F w v N) = 0 := by
  exact sub_eq_zero.mpr (split_mean row (scaled_past hw huv (by omega) z)
    (future_ending hw le_rfl h.finalW hv z))

theorem cov_norm {Ω : Type*} [Fintype Ω] (P : Law Ω) (f g : Ω → R)
    {A B : ℝ} (hfg : l1 P (fun x => f x * g x) ≤ B)
    (hg : ∀ x, ‖g x‖ ≤ A) (hf : l1 P f * A ≤ B) :
    ‖cov P f g‖ ≤ 2*B := by
  rw [two_mul, cov]
  refine (norm_sub_le _ _).trans (add_le_add ((mean_norm _ _).trans hfg) ?_)
  rw [norm_mul]
  exact (mul_le_mul (mean_norm _ _) ((mean_norm _ _).trans (l1_le P hg))
    (norm_nonneg _) (l1_nonneg P f)).trans hf

end Scan

end FlagRecovery.Pressure
