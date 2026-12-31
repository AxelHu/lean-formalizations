import Nested.Inverse
import Wagers.Budget

/-! # Backward evolution and the norm needed to read it -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Nested
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past

section Orbit

open Matrix
variable {Ω A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] {d k j : ℕ}
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {L : Form d (Y × A)}
    {X : Ω → Frame d} {Z : Ω → Block d} {e : Block d} {x : Ω} {q ε : ℝ}

structure Step (L : Form d (Y × A)) (v : Ω → Y) (a : Ω → A)
    (T : Ω → Ω) (X : Ω → Frame d) (Z : Ω → Block d) (x : Ω) : Prop where
  first : CutRecovery.Lower (X x)
  link : Join (X x) (L.K (v x,a x)) (X (T x)) (L.s (v x,a x))
  point : Z x = L.evaluate (v x,a x) (Z (T x))

def logs (L : Form d (Y × A)) (v : Ω → Y) (a : Ω → A) (i : Fin d) (x : Ω) :=
  log |L.s (v x,a x) i|

def attempt (L : Form d (Y × A)) (v : Ω → Y) (a : Ω → A) (T : Ω → Ω)
    (x : Ω) (z : Block d) := Wagers.proposal v a T (back L) x z

theorem iterate_error (h : ∀ t : ℕ, Step L v a T X Z (T^[t] x)) (z : Block d)
    (i : Fin d) (t : ℕ) :
    |err (X (T^[t] x)) (Z (T^[t] x)) (attempt L v a T x z t) i| =
    exp (-Likelihood.score T (logs L v a i) t x) * |err (X x) (Z x) z i| := by
  induction t generalizing x z with
  | zero => simp [attempt,Wagers.proposal,Likelihood.score]
  | succ t ih =>
    have h₀ : Step L v a T X Z x := h 0
    have h' (m : ℕ) : Step L v a T X Z (T^[m] (T x)) := by
      rw [← Function.iterate_succ_apply]
      exact h _
    rw [Function.iterate_succ_apply,attempt,Wagers.successor]
    rw [← attempt,ih h',modulus h₀.link h₀.point,Likelihood.score_succ,
      neg_add,exp_add]
    unfold logs
    ring

end Orbit

section Magnitude

open Matrix
variable {d : ℕ} {X : Frame d} {A : Atlas.Square (Fin d)} {z y : Block d} {b : ℝ}

def weight (A : Atlas.Square (Fin d)) := ∑ i, ∑ j, |A i j|

lemma weight_nn (A : Atlas.Square (Fin d)) : 0 ≤ weight A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma weight_m {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Frame d} (h : BorelFrame X) :
    Measurable fun x ↦ weight (X x).val :=
  Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    continuous_abs.measurable.comp (h i j)

theorem row_bound (h : ∀ i j, i < j → A i j = 0)
    (i : Fin d) (hz : ∀ j, j ≤ i → |z j| ≤ b) :
    |(A *ᵥ z) i| ≤ weight A * b := by
  have hb := (abs_nonneg _).trans (hz i le_rfl)
  have hs : ∑ j, |A i j| ≤ weight A :=
    Finset.single_le_sum (f := fun i ↦ ∑ j, |A i j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  refine (Finset.abs_sum_le_sum_abs (fun j ↦ A i j*z j) Finset.univ).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hs hb))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rcases le_or_gt j i with hj|hj
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hz j hj) (abs_nonneg _)
  rw [h i j hj,abs_zero,zero_mul,abs_zero,zero_mul]

theorem show_error (h : CutRecovery.Lower X) (i : Fin d)
    (hz : ∀ j, j ≤ i → |err X y z j| ≤ b) :
    dist (y i) (z i) ≤ weight X.val * b := by
  have ht := row_bound h.left i hz
  rw [err,mulVec_mulVec,Units.val_inv,one_mulVec,Pi.sub_apply] at ht
  rwa [dist_comm,Real.dist_eq]

end Magnitude

end Nested
end
