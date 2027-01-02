import LSRows

/-! Unused slots pay for Fourier dimension even after composing two witnesses. -/
open Finset
noncomputable section
namespace LinearSums

variable {κ : Type*} {u v w : Row κ}

def lost (g : Witness v w) (f : κ → ℝ) : Input w :=
  fun j => if g.slots j = none then f (w.color j) else 0

def cost (g : Witness v w) (f : κ → ℝ) : ℝ := ∑ j, lost g f j

theorem lost_nonneg (g : Witness v w) {f : κ → ℝ} (hf : ∀ x, 0 ≤ f x) (j : Fin w.n) :
    0 ≤ lost g f j := by
  unfold lost
  split
  · exact hf _
  · exact le_rfl

theorem cost_nonneg (g : Witness v w) {f : κ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ cost g f := sum_nonneg (fun j _ => lost_nonneg g hf j)

theorem self_cost (w : Row κ) (f : κ → ℝ) : cost (refl w) f = 0 := by
  simp [cost, lost, refl]

theorem empty_cost (w : Row κ) (f : κ → ℝ) : cost (unused w) f = ∑ i, f (w.color i) := by
  simp [cost, lost, unused]

theorem pull_increases (g : Witness v w) (x : Input v) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, x i ≤ ∑ j, pull g.slots x j := by
  rw [← sum_fiberwise univ g.slots (pull g.slots x), Fintype.sum_option]
  have hn (j) : 0 ≤ pull g.slots x j := by
    simp only [pull]
    cases g.slots j with
    | none => exact le_rfl
    | some i => exact hx i
  apply le_add_of_nonneg_of_le (sum_nonneg (fun j _ => hn j))
  apply sum_le_sum
  intro i _
  obtain ⟨j,hj⟩ := g.hits i
  have hm : j ∈ univ.filter (fun y => g.slots y = some i) :=
    mem_filter.mpr ⟨mem_univ _,hj⟩
  have h := single_le_sum (fun z _ => hn z) hm
  exact le_trans (le_of_eq (by simp [pull,hj])) h

theorem loss_id (a : Witness u v) (b : Witness v w) (f : κ → ℝ) (j : Fin w.n) :
    lost (compose a b) f j = lost b f j + pull b.slots (lost a f) j := by
  cases h : b.slots j with
  | none => simp [lost,compose,pull,h]
  | some i =>
    simp [lost,compose,pull,h,b.colors j i h]

theorem cost_comp (a : Witness u v) (b : Witness v w)
    {f : κ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    cost a f + cost b f ≤ cost (compose a b) f := by
  unfold cost
  simp only [loss_id, sum_add_distrib]
  rw [add_comm]
  exact add_le_add_right (pull_increases b (lost a f) (lost_nonneg a hf)) _

/-- In the independence bound, first pay all the missing slots inside the
chosen block. The slots outside it may then be charged in full. -/
theorem absorb_inside {a b x y z : ℝ} (h : min 1 (a+x) ≤ b)
    (hy : 0 ≤ y) (hz : z ≤ y) :
    min 1 (a+(x+z)) ≤ min 1 (b+y) := by
  apply le_min (min_le_left _ _)
  rcases min_le_iff.mp h with hl|hr
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

end LinearSums
