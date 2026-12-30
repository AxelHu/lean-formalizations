import DriftWindow
import TiltedMaximum

noncomputable section
namespace FlagRecovery.Records
open Finset

namespace Tilt
open Ball

variable {a : ℕ → ℕ → ℝ} {T c R δ : ℝ} {e q l u n : ℕ} {s : ℕ → ℝ}

def partition (a : ℕ → ℕ → ℝ) (T δ : ℝ) (e q n : ℕ) (s : ℕ → ℝ) :=
  total n (fun k => cost (a k) T e (q+1) (drifted s δ k))

/-- Compare a log-sum of the actual prefix kernels with any second
centred maximum. H accounts for the time error multiplied by the drift.
J allows centring at the deterministic rather than random endpoint. -/
theorem transition {ι : Type*} {t : Finset ι} {g v : ι → ℝ} {E H J z : ℝ}
    (w : Window a T c R e q l u n) (ht : t.Nonempty)
    (hd : |δ| ≤ c) (ho : Osc s n (c - |δ|) R)
    (fwd : Match (Icc l u) t s (fun k => δ * k) g v E H)
    (back : Match t (Icc l u) g v s (fun k => δ * k) E H)
    (centre : |(Icc l u).sup' (nonempty_Icc.mpr w.begins) (fun k => δ * k) - z| ≤ J) :
    |Real.log (partition a T δ e q n s) - z - top t ht g v| ≤
      3*R + Real.log (n+1 : ℝ) + E + 2*H + J := by
  have ha := w.drift hd ho
  have hb := stable (nonempty_Icc.mpr w.begins) ht fwd back
  have hR := w.error
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) + 1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  unfold partition
  change |((Icc l u).sup' (nonempty_Icc.mpr w.begins) (drifted s δ) -
    (Icc l u).sup' (nonempty_Icc.mpr w.begins) (fun k => δ * k)) -
    top t ht g v| ≤ E + 2 * H at hb
  dsimp only [drifted] at ha ⊢
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2,
    (abs_le.mp centre).1,(abs_le.mp centre).2,ha.1,ha.2]

theorem to_endpoint (w : Window a T c R e q l u n) (hd : |δ| ≤ c)
    (ho : Osc s n (c - |δ|) R) (hne : 0 < |δ|) {M E : ℝ}
    (hf : ∀ i ∈ Icc l u, |s i| ≤ M)
    {j : ℕ} (hj : j ∈ Icc l u)
    (maximizer : ∀ i ∈ Icc l u, δ * i ≤ δ * j)
    (modulus : ∀ i ∈ Icc l u, |(i:ℝ) - j| ≤ 2*M / |δ| → s i ≤ s j + E) :
    |Real.log (partition a T δ e q n s) - δ * j - s j| ≤
      3*R + Real.log (n+1 : ℝ) + E := by
  have hs := nonempty_Icc.mpr w.begins
  have hb := either_endpoint hs s (fun i => (i:ℝ)) hj hne maximizer hf modulus
  have eq : (Icc l u).sup' hs (fun k => δ * k) = δ * j :=
    le_antisymm (sup'_le hs _ maximizer) (le_sup' (fun k : ℕ => δ * k) hj)
  unfold top at hb
  rw [eq] at hb
  change |(Icc l u).sup' hs (drifted s δ) - δ * j - s j| ≤ E at hb
  have ha := w.drift hd ho
  have hR := w.error
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) + 1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  unfold partition
  dsimp only [drifted] at ha ⊢
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2,ha.1,ha.2]

end Tilt
end FlagRecovery.Records
