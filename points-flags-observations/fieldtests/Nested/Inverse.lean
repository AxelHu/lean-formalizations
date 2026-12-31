import Shorten.Transfer

/-! # Inverse proposals and their error in the moving frame -/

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

section Back

open Matrix
variable {W : Type*} [MeasurableSpace W] {d : ℕ} {L : Form d W} {w : W}
    {X Y : Frame d} {s : Block d} {y z : Block d}

def back (L : Form d W) (u : W × Block d) :=
  ((L.K u.1 * axes (L.s u.1))⁻¹ : Frame d).val *ᵥ (u.2 - L.b u.1)

lemma axes_m {B : W → Block d} (hB : ∀ i, Measurable fun w ↦ B w i) :
    BorelFrame (fun w ↦ axes (B w)) := by
  intro i j
  change Measurable (fun w ↦ diagonal (fun k ↦ unitEntry (B w k)) i j)
  rw [show (fun w ↦ diagonal (fun k ↦ unitEntry (B w k)) i j) =
    fun w ↦ if i = j then unitEntry (B w i) else 0 by
      funext w
      rw [diagonal_apply]]
  exact Measurable.ite (by by_cases hi : i = j <;> simp [hi])
    (unitEntry_m.comp (hB _)) measurable_const

lemma back_m (L : Form d W) : Measurable (back L) := by
  have h : BorelFrame (fun w ↦ L.K w * axes (L.s w)) := by
    intro i j
    change Measurable (fun w ↦ ((L.K w).val * (axes (L.s w)).val) i j)
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun k _ ↦ (L.axes i k).mul (axes_m L.lengths k j)
  refine measurable_pi_lambda _ fun i ↦ ?_
  simp only [back,mulVec,dotProduct,Pi.sub_apply]
  exact Finset.measurable_fun_sum _ fun j _ ↦ ((h.inverse i j).comp measurable_fst).mul
    (((measurable_pi_apply j).comp measurable_snd).sub ((L.offsets j).comp measurable_fst))

lemma back_eq (h : ∀ i, L.s w i ≠ 0) (z : Block d) : L.evaluate w (back L (w,z)) = z := by
  have he : L.linear w = (L.K w * axes (L.s w) : Frame d).val := by
    rw [Units.val_mul,axes_val h]
    rfl
  rw [Form.evaluate,he,back]
  simp only [mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mulVec]
  exact add_sub_cancel _ _

end Back

section Moving

open Matrix
variable {W : Type*} [MeasurableSpace W] {d : ℕ} {L : Form d W} {w : W}
    {X Y : Frame d} {s : Block d} {y z : Block d}
variable {y' : Block d}

def err (X : Frame d) (y z : Block d) := X.inv *ᵥ (z-y)

lemma transformed (h : Join X (L.K w) Y (L.s w)) :
    diagonal (L.s w) * Y.inv = X.inv * L.linear w := by
  have h₀ : X.val * diagonal (L.s w) = L.linear w * Y.val := h.product
  calc
    _ = X.inv * (X.val * diagonal (L.s w)) * Y.inv := by
      rw [← Matrix.mul_assoc,Units.inv_val,Matrix.one_mul]
    _ = _ := by rw [h₀,Matrix.mul_assoc,Matrix.mul_assoc,Units.val_inv,Matrix.mul_one]

lemma propagate (h : Join X (L.K w) Y (L.s w)) (hy : y = L.evaluate w y') (z : Block d) :
    diagonal (L.s w) *ᵥ err Y y' (back L (w,z)) = err X y z := by
  rw [err,err,mulVec_mulVec,transformed h,← mulVec_mulVec,mulVec_sub,hy]
  have ht := back_eq h.nz z
  rw [Form.evaluate] at ht ⊢
  congr 1
  have hh := eq_sub_of_add_eq' ht
  rw [hh]
  abel

lemma modulus (h : Join X (L.K w) Y (L.s w)) (hy : y = L.evaluate w y') (z : Block d)
    (i : Fin d) :
    |err Y y' (back L (w,z)) i| = exp (-log |L.s w i|) * |err X y z i| := by
  rw [exp_neg,exp_log (abs_pos.mpr (h.nz i)),← propagate h hy z]
  simp only [Matrix.mulVec,dotProduct,diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,abs_mul,inv_mul_cancel_left₀ (abs_ne_zero.mpr (h.nz _))]

end Moving

end Nested
end
