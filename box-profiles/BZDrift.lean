import BZCapStep

/-! # Passing the one-step inequality to a deficit below a fixed level -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

def dip (a x : ℝ) := max (a-x) 0

theorem dip_nn (a x : ℝ) : 0 ≤ dip a x := le_max_right _ _

theorem dip_lip (a x y : ℝ) : |dip a x - dip a y| ≤ |x-y| := by
  have h1 := le_abs_self (x-y)
  have h2 := neg_le_abs (x-y)
  have h3 := abs_nonneg (x-y)
  unfold dip
  simp only [abs_le, max_def]
  split_ifs <;> constructor <;> linarith

variable {ι : Type} [Fintype ι] [Nonempty ι]

def loss (x : ℝ) (f : ι → ℝ) : ℝ := max (avg f-x) 0

def travel (x : ℝ) (f : ι → ℝ) : ℝ := avg (fun i => |f i-x|)

theorem dip_avg (a x : ℝ) (f : ι → ℝ) :
    dip a x ≤ avg (fun i => dip a (f i)) + loss x f := by
  have c := avg_mono (f := fun i => a-f i) (g := fun i => dip a (f i))
    (fun i => le_max_left _ _)
  rw [avg_sub,avg_const] at c
  refine max_le ?_ (add_nonneg (avg_nn fun i => dip_nn _ _) (le_max_right _ _))
  have h : avg f-x ≤ loss x f := le_max_left _ _
  linarith

/-- No probability estimate on the amount of a single drop is assumed. -/
theorem dip_step (a x : ℝ) (f : ι → ℝ) {δ : ℝ} (hd : 0 ≤ δ) (m : ℕ) :
    caps δ m (dip a x) ≤ avg (fun i => caps δ m (dip a (f i))) +
      m * loss x f + 2 * (Fintype.card ι:ℝ) * travel x f := by
  have h := caps_step (fun i => dip a (f i)) (fun i => dip_nn _ _) hd
    (dip_nn a x) (show 0 ≤ loss x f from le_max_right _ _) (dip_avg a x f) m
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (avg_mono fun i => dip_lip a (f i) x) (by positivity)))

end BoxRank
