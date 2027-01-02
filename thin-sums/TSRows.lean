import TSAbsorb
import TSLast
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open Finset
namespace ThinSums

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {A : ι → E →ₗ[ℝ] V} {σ : E →ₗ[ℝ] ℝ}
variable {u : E} {r : ι → ℕ} {L : ι → V →ₗ[ℝ] ℝ}
variable {B β d a R : ℝ} {x : ι → E} {v : V}

def rowConstant (q : ℕ) (B : ℝ) := B + B^2 + q * B^2

/-- x consists of the displacements in the graph factors, and v is the
    actual image displacement. The last hypothesis is the Taylor bound. -/
theorem RecoveryOn.row_estimate (h : RecoveryOn A σ u univ r L)
    (hb : 0 < β) (hB : 0 < B) (ha : 0 ≤ a) (hr : 0 ≤ R)
    (hl : ∀ i y, |L i y| ≤ B * ‖y‖)
    (hc : ∀ i j z, |L i (A j z)| ≤ B * ‖z‖)
    (hX : ∀ j, ‖x j‖ ≤ B * |σ (x j)| ^ β)
    (hv : ‖v‖ ≤ R) (hT : ‖∑ j, A j (x j) - v‖ ≤ B * a ^ d) :
    RowBound r (fun i => |σ (x i)|) β (rowConstant (Fintype.card ι) B) (R + a ^ d) := by
  intro i t ht hp
  have had := Real.rpow_nonneg ha d
  have htb := Real.rpow_nonneg ht β
  have he : σ (x i) = L i (∑ j, A j (x j)) - ∑ j ∈ univ.erase i, L i (A j (x j)) := by
    rw [map_sum, ← add_sum_erase _ _ (mem_univ i),
        h.2.2.2 i (mem_univ i) i (mem_univ i) le_rfl]
    simp
  have hy : |L i (∑ j, A j (x j))| ≤ B * (B * a ^ d + R) :=
    (hl _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_norm_sub_add _ v).trans (add_le_add hT hv)) hB.le)
  have hz (j : ι) (hj : j ∈ univ.erase i) : |L i (A j (x j))| ≤ B^2 * t ^ β := by
    rcases lt_or_ge (r j) (r i) with hjr | hjr
    · have hu := (hX j).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (hp j hjr) hb.le) hB.le)
      rw [sq, mul_assoc]
      exact (hc i j _).trans (mul_le_mul_of_nonneg_left hu hB.le)
    · rw [h.2.2.2 i (mem_univ i) j (mem_univ j) hjr,
          if_neg (mem_erase.mp hj).1, abs_zero]
      positivity
  have hw : |∑ j ∈ univ.erase i, L i (A j (x j))| ≤
      Fintype.card ι * (B^2 * t ^ β) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_card_nsmul _ _ _ hz).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
  change |σ (x i)| ≤ _
  rw [he]
  apply (abs_sub _ _).trans
  apply (add_le_add hy hw).trans
  unfold rowConstant
  linarith [show 0 ≤ B * a ^ d by positivity, show 0 ≤ B^2 * R by positivity,
    show 0 ≤ (Fintype.card ι : ℝ) * B^2 * R by positivity,
    show 0 ≤ (Fintype.card ι : ℝ) * B^2 * a ^ d by positivity,
    show 0 ≤ B * t ^ β by positivity, show 0 ≤ B^2 * t ^ β by positivity]

end ThinSums
