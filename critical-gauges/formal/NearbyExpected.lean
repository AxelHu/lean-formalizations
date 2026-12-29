import NearbyProduct
import Mathlib.Analysis.Subadditive

/-! Uniform finite-time bounds for the Lyapunov exponent. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

variable {p q : ℝ}

def ell (z : Params) (w : Path) := log (spanX z w)
def expected (z : Params) (p : ℝ) (n : ℕ) := avg p (ell z) n []
def exponent (z : Params) (p : ℝ) := limUnder atTop (fun n : ℕ => expected z p n / n)

theorem Small.split (h : Small z) (u v : Path) :
    ell z u + ell z v ≤ ell z (u ++ v) ∧
    ell z (u ++ v) ≤ ell z u + ell z v + log 3 := by
  have a := h.span_pos u
  have b := h.span_pos v
  have c := h.span_pos (u++v)
  obtain ⟨lo,hi⟩ := h.mult u v
  unfold ell
  rw [← log_mul a.ne' b.ne',← log_mul (mul_pos a b).ne' (by norm_num)]
  exact ⟨log_le_log (mul_pos a b) lo,log_le_log c (hi.trans_eq (mul_comm _ _))⟩

theorem Small.after (h : Small z) (a : Range p) (u : Path) (n : ℕ) :
    ell z u + expected z p n ≤ avg p (ell z) n u ∧
    avg p (ell z) n u ≤ ell z u + expected z p n + log 3 := by
  have l := avg_mono a.1.le a.lt.le (f := fun v => ell z v + ell z u)
    (g := fun v => ell z (u++v)) (fun v => by linarith only [(h.split u v).1]) n []
  have r := avg_mono a.1.le a.lt.le (f := fun v => ell z (u++v))
    (g := fun v => ell z v + (ell z u + log 3))
    (fun v => by linarith only [(h.split u v).2]) n []
  rw [avg_translate,← avg_shift,List.append_nil] at l r
  unfold expected
  constructor <;> linarith only [l,r]

theorem Small.almost (h : Small z) (a : Range p) (n m : ℕ) :
    expected z p n + expected z p m ≤ expected z p (n+m) ∧
    expected z p (n+m) ≤ expected z p n + expected z p m + log 3 := by
  have l := avg_mono a.1.le a.lt.le (f := fun u => ell z u + expected z p m)
    (g := avg p (ell z) m) (fun u => (h.after a u m).1) n []
  have r := avg_mono a.1.le a.lt.le (f := avg p (ell z) m)
    (g := fun u => ell z u + (expected z p m + log 3))
    (fun u => by linarith only [(h.after a u m).2]) n []
  rw [avg_translate,← avg_add] at l r
  unfold expected at *
  constructor <;> linarith only [l,r]

theorem Small.scale_bounds (h : Small z) (a : Range p) (n : ℕ) (w : Path) :
    (w.length+n : ℕ)*log (59/100) ≤ avg p (ell z) n w ∧
    avg p (ell z) n w ≤ (w.length+n : ℕ)*log (61/100) := by
  induction n generalizing w with
  | zero =>
    have x := log_le_log (by positivity) (h.powers w).1
    have y := log_le_log (h.span_pos _) (h.powers w).2
    rw [log_pow] at x y
    exact ⟨x,y⟩
  | succ n ih =>
    have s (i : Bool) := ih (w++[i])
    simp only [List.length_append,List.length_singleton,add_assoc,add_comm 1 n] at s
    have l := mul_le_mul_of_nonneg_left (s false).1 a.left.le
    have r := mul_le_mul_of_nonneg_left (s true).1 a.1.le
    have u := mul_le_mul_of_nonneg_left (s false).2 a.left.le
    have v := mul_le_mul_of_nonneg_left (s true).2 a.1.le
    rw [avg]
    constructor <;> linarith only [l,r,u,v]

theorem Small.expect_bounds (h : Small z) (a : Range p) (n : ℕ) :
    (n:ℝ)*log (59/100) ≤ expected z p n ∧ expected z p n ≤ (n:ℝ)*log (61/100) := by
  simpa only [List.length_nil,zero_add] using h.scale_bounds a n []

theorem Small.expected_mono (h : Small z) (a : Range p) (b : Range q) (le : p ≤ q) (n : ℕ) :
    expected z p n ≤ expected z q n := by
  have shift (u : Path) (n : ℕ) :
      avg q (ell z) n (u++[false]) ≤ avg q (ell z) n (u++[true]) := by
    have d := avg_mono b.1.le b.lt.le (f := fun v => ell z ((u++[false])++v))
      (g := fun v => ell z ((u++[true])++v))
      (fun v => log_le_log (h.span_pos _) (h.change_bit u v)) n []
    rw [← avg_shift,← avg_shift,List.append_nil,List.append_nil] at d
    exact d
  suffices ∀ u : Path, avg p (ell z) n u ≤ avg q (ell z) n u from this []
  induction n with
  | zero => exact fun _ => le_rfl
  | succ n ih =>
    intro u
    have x := mul_le_mul_of_nonneg_left (ih (u++[false])) a.left.le
    have y := mul_le_mul_of_nonneg_left (ih (u++[true])) a.1.le
    have t := mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (shift u n))
    simp only [avg]
    linarith only [x,y,t]

end Critical.Cantor.Near
end
