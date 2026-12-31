import Increments.Growth

/-! # The inverse of the next coordinate after observing the preceding ones -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Increments
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past
open Likelihood

section Next

variable {d l : ℕ} {i : Fin d} {z y : Block d} {W : Type*} [MeasurableSpace W]

def next {l : ℕ} (z : Block l) (x : ℝ) : Block (l+1) :=
  Fin.snoc (α := fun _ ↦ ℝ) z x

@[simp] lemma next_old (z : Block l) (x : ℝ) (j : Fin l) :
    next z x j.castSucc = z j := Fin.snoc_castSucc _ _ _

@[simp] lemma next_new (z : Block l) (x : ℝ) :
    next z x (Fin.last l) = x := Fin.snoc_last _ _

lemma all_coordinates (i : Fin d) (z : Block d) :
    next (start i.isLt.le z) (z i) = start i.isLt z := by
  funext j
  induction j using Fin.lastCases with
  | last => rw [next_new]; rfl
  | cast k => rw [next_old]; rfl

lemma old_coordinates (i : Fin d) (z : Block d) :
    start (Nat.le_succ i.val) (start i.isLt z) = start i.isLt.le z := rfl

lemma measurable_next {g : W → Block l} {r : W → ℝ} (hg : Measurable g) (hr : Measurable r) :
    Measurable (fun w ↦ next (g w) (r w)) := by
  refine measurable_pi_lambda _ fun j ↦ ?_
  induction j using Fin.lastCases with
  | last => simpa only [next_new] using (show Measurable (fun w ↦ r w) from hr)
  | cast k =>
    simp only [next_old]
    exact (measurable_pi_apply k).comp hg

end Next

section Last

variable {d l : ℕ} {i : Fin d} {z y : Block d} {W : Type*} [MeasurableSpace W]
variable {D : Form d W} {w : W}

def previous (i : Fin d) (D : Form d W) (w : W) (z : Block i.val) (u : ℝ) :=
  takeBack i.isLt D w (next z u) (Fin.last i.val)

lemma previous_add (hk : CutRecovery.Lower (D.K w)) (i : Fin d) (z : Block i.val) (u v : ℝ) :
    previous i D w z u - previous i D w z v = (u-v) / D.s w i := by
  unfold previous takeBack
  rw [← sub_div]
  congr 1
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,Pi.sub_apply,next_old,next_new,
    headBlock,Matrix.submatrix_apply,Matrix.mul_diagonal,Pi.one_apply,mul_one]
  change (_ + (D.K w).inv i i * _) - (_ + (D.K w).inv i i * _) = _
  rw [hk.counit]
  ring

lemma previous_value (hk : CutRecovery.Lower (D.K w)) (hs : ∀ j, D.s w j ≠ 0)
    (he : y = D.evaluate w z) (i : Fin d) :
    previous i D w (start i.isLt.le y) (y i) = z i := by
  rw [previous,all_coordinates,← taken i.isLt hk hs he]
  rfl

lemma previous_dist (hk : CutRecovery.Lower (D.K w)) (hs : ∀ j, D.s w j ≠ 0)
    (he : y = D.evaluate w z) (i : Fin d) (u : ℝ) :
    dist (z i) (previous i D w (start i.isLt.le y) u) =
      exp (-log |D.s w i|) * dist (y i) u := by
  rw [Real.dist_eq,Real.dist_eq,← previous_value hk hs he i,previous_add hk,
    abs_div,exp_neg,exp_log (abs_pos.mpr (hs _)),div_eq_mul_inv,mul_comm]

end Last

section Update

variable {d : ℕ} {Ξ A : Type*} [MeasurableSpace Ξ] [MeasurableSpace A]
    {i : Fin d} {H : Form d (Ξ × A)} {R : Ξ × A → Ξ}
    {Z : Ξ × (ℕ → A) → Block d} {X : Ξ × (ℕ → A) → Frame d} {x : Ξ × (ℕ → A)}

def update (H : Form d (Ξ × A)) (i : Fin d) (u : ((Ξ × Block i.val) × A) × ℝ) :=
  previous i H (u.1.1.1,u.1.2) u.1.1.2 u.2

lemma update_m (H : Form d (Ξ × A)) (i : Fin d) : Measurable (update H i) := by
  refine (measurable_pi_apply (Fin.last i.val)).comp (taken_m i.isLt H ?_ ?_)
  · exact measurable_fst.fst.fst.prodMk measurable_fst.snd
  exact measurable_next measurable_fst.fst.snd measurable_snd

theorem control (h : StepAt H R X Z x) (i : Fin d) :
    Stretch (update H i) (walk R) (fun z ↦ (z.1,start i.isLt.le (Z z))) letter
      (fun z ↦ Z z i) (fun z ↦ -Triangles.cost H i z) x :=
  fun u ↦ (previous_dist h.link.word h.link.nz h.point i u).le

end Update

end Increments
end
