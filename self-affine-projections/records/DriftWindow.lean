import Window

noncomputable section
namespace FlagRecovery.Records
open Finset

namespace Ball

def drifted (s : ℕ → ℝ) (δ : ℝ) (k : ℕ) := s k + δ * k

variable {s : ℕ → ℝ} {n : ℕ} {c R δ : ℝ}

theorem Osc.relax (ho : Osc s n (c - |δ|) R) (hR : 0 ≤ R) :
    Osc s n c R := by
  intro k hk j hj
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self c (abs_nonneg δ)) (by norm_num : (0:ℝ) ≤ 4))
      (abs_nonneg ((k:ℝ) - j))) hR
  linarith [Real.sqrt_le_sqrt h, ho k hk j hj]

/-- The clock penalty absorbs any drift whose modulus is at most the
available slope. Only the centred walk is required to satisfy Osc. -/
theorem drift_cost {f : ℕ → ℝ} {k j : ℕ} (hd : |δ| ≤ c) (hR : 0 ≤ R)
    (ho : Osc s n (c - |δ|) R) (hk : k ≤ n) (hj : j ≤ n)
    (h : Pays s f c R k j) :
    f k + δ * k ≤ drifted s δ j + 3 * R := by
  have d : δ * ((k:ℝ)-j) ≤ |δ| * |(k:ℝ)-j| :=
    (le_abs_self _).trans_eq (abs_mul _ _)
  have b := absorb (sub_nonneg.mpr hd) (abs_nonneg ((k:ℝ)-j)) hR
  unfold drifted
  linarith [ho k hk j hj, h.1]

namespace Window
variable {a : ℕ → ℕ → ℝ} {T : ℝ} {e q l u : ℕ} (w : Window a T c R e q l u n)
include w

theorem drift (hd : |δ| ≤ c) (ho : Osc s n (c - |δ|) R) :
    let peak := (Icc l u).sup' (nonempty_Icc.mpr w.begins) (drifted s δ)
    let Z := total n (fun t => cost (a t) T e (q+1) (drifted s δ t))
    peak ≤ Real.log Z ∧ Real.log Z ≤ peak + 3*R + Real.log (n+1 : ℝ) := by
  dsimp only
  constructor
  · obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup' (nonempty_Icc.mpr w.begins) (drifted s δ)
    have h := log_total_ge (f := fun t => cost (a t) T e (q+1) (drifted s δ t))
      ((mem_Icc.mp hj).2.trans w.ends)
    dsimp only at h
    rw [w.exact_cost (s := drifted s δ) hj] at h
    rwa [eq]
  · apply log_total_le
    intro k hk
    obtain ⟨j,hj,h⟩ := w.pay (ho.relax w.error) hk
    have upper := drift_cost hd w.error ho hk ((mem_Icc.mp hj).2.trans w.ends) h
    have eq : cost (a k) T e (q+1) (drifted s δ k) =
        cost (a k) T e (q+1) (s k) + δ * k := by
      unfold cost drifted
      ring
    rw [eq]
    exact upper.trans (add_le_add (le_sup' (drifted s δ) hj) le_rfl)

end Window
end Ball
end FlagRecovery.Records
