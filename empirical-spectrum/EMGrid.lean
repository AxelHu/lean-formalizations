import STTransfer

/-! # Moving affine grids at the critical Hausdorff exponent -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

open Simultaneous
open scoped ENNReal

/-- The grid may be arbitrarily shifted at every level. We work on the real
line, so the first and last cells have no special status. -/
def grid (Q : ℕ) (y ρ : ℝ) : Set ℝ :=
  {x | ∃ m : ℤ, (m+y)/Q ≤ x ∧ x ≤ (m+y)/Q + ρ}

theorem grid_mesh {Q : ℕ} {y ρ e : ℝ} (hq : 0 < Q)
    (hu : 1 ≤ Q*e) (hd : ρ ≤ e) :
    mesh (grid Q y ρ) e ρ := by
  intro a
  let m := ⌈(Q:ℝ)*a-y⌉
  have he : 0 < e := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hu)
    (Nat.cast_nonneg Q)
  have hq' : 0 < (Q:ℝ) := by positivity
  refine ⟨(m+y)/Q, ?_, ?_, fun x hx => ⟨m,hx.1,hx.2⟩⟩
  · apply (le_div_iff₀ hq').mpr
    have : (Q:ℝ)*a-y ≤ m := Int.le_ceil _
    linarith
  · have hm : (m:ℝ) < (Q:ℝ)*a-y+1 := Int.ceil_lt_add_one _
    have hh : ((m:ℝ)+y)/Q ≤ a+e := (div_le_iff₀ hq').mpr (by linarith)
    linarith

theorem power_mesh {v s c C : ℝ} {Q : ℕ} (y : ℝ)
    (hv : 0 < v) (hv' : v < 1) (hs : s < 1)
    (hc : 0 < c) (hd : c ≤ C) (hq : 0 < Q) (n : ℕ)
    (hu : 1 ≤ Q*(C*(v^s)^n)) :
    mesh (grid Q y (c*v^n)) (C*(v^s)^n) (c*v^n) := by
  apply grid_mesh hq hu
  have hh : v ≤ v^s := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hv hv'.le hs.le
  exact mul_le_mul hd (pow_le_pow_left₀ hv.le hh n) (by positivity) (hc.le.trans hd)

/-- Infinite measure at the endpoint for countably many independent grid
requirements. No compatibility between phases of different systems is used. -/
theorem grids {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (v c C : ℕ → ℝ) (Q : ℕ → ℕ → ℕ) (y : ℕ → ℕ → ℝ)
    (hv : ∀ i, 0 < v i) (hvs : ∀ i, v i < 1) (hc : ∀ i, 0 < c i)
    (hd : ∀ i, c i ≤ C i)
    (hu : ∀ i N, ∃ n ≥ N, 0 < Q i n ∧ 1 ≤ Q i n*(C i*((v i)^s)^n))
    (a R : ℝ) (hR : 0 < R) :
    MeasureTheory.Measure.hausdorffMeasure s
      (Set.Icc a (a+R) ∩ ⋂ i, infinitelyOften
        (fun n => grid (Q i n) (y i n) (c i*(v i)^n))) = ∞ := by
  apply Avoid.all_tails hs hs' _ a R hR
  intro i N
  have hvpow := Real.rpow_pos_of_pos (hv i) s
  have hlt := Real.rpow_lt_one (hv i).le (hvs i) hs
  apply Avoid.one_level hs hs'.le ((hc i).trans_le (hd i)) (hc i)
    hvpow (hv i) hlt le_rfl _ N
  intro j
  obtain ⟨n,hn,hq,h⟩ := hu i j
  exact ⟨n,hn,power_mesh (y i n) (hv i) (hvs i) hs' (hc i) (hd i) hq n h⟩

end Empirical
