import FlagTiles.Physical

/-! # Comparing actual roots at two rounded absolute times -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Rounding

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {K A U V : Frame d} {s t r : Block d}

lemma Gap.then_stack (hg : Gap r s H) (t : Block d) :
    Gap (stack r t) (stack s t) H := by
  intro i j hij
  rw [root_stack,root_stack,abs_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hg i j hij) (abs_nonneg _)

/-- Each absolute length is rounded upwards by a factor at most H.
One H suffices for the ratio in either direction. -/
def Round (r s : Block d) (H : ℝ) :=
  ∀ i, |unitEntry (r i)| ≤ |unitEntry (s i)| ∧ |unitEntry (s i)| ≤ H * |unitEntry (r i)|

theorem rounding (h : Round r s H) : Gap r s H ∧ Gap s r H := by
  have rel (s : Block d) (i j : Fin d) :
      |root s i j| = |unitEntry (s i)| / |unitEntry (s j)| := by
    rw [root,abs_mul,abs_inv,div_eq_mul_inv]
  constructor
  · intro i j _
    rw [rel,rel,← mul_div_assoc,div_le_div_iff₀ (abs_pos.mpr (nz _)) (abs_pos.mpr (nz _))]
    apply (mul_le_mul_of_nonneg_right (h i).1 (abs_nonneg _)).trans
    exact (mul_le_mul_of_nonneg_left (h j).2 (abs_nonneg _)).trans_eq (by ring)
  · intro i j _
    rw [rel,rel,← mul_div_assoc,div_le_div_iff₀ (abs_pos.mpr (nz _)) (abs_pos.mpr (nz _))]
    exact mul_le_mul (h i).2 (h j).1 (abs_nonneg _) ((abs_nonneg _).trans (h i).2)

def relative_width (s w : Block d) : Block d :=
  fun i ↦ unitEntry (s i) / unitEntry (w i)

lemma restore_width (s w : Block d) : stack w (relative_width s w) = fun i ↦ unitEntry (s i) := by
  funext i
  have h : relative_width s w i ≠ 0 := div_ne_zero (nz _) (nz _)
  unfold stack
  rw [show unitEntry (relative_width s w i) = relative_width s w i from if_neg h]
  exact mul_div_cancel₀ _ (nz _)

theorem align_rounding (s : Block d) (h : Round r t H) :
    Gap (stack r (relative_width s t)) s H ∧ Gap s (stack r (relative_width s t)) H := by
  have he (i j) : root (stack t (relative_width s t)) i j = root s i j := by
    rw [restore_width]
    simp only [root,show ∀ a, unitEntry (unitEntry a) = unitEntry a from fun a ↦ if_neg (nz a)]
  obtain ⟨ha,hb⟩ := rounding h
  exact ⟨fun i j hij ↦ by rw [← he i j]; exact ha.then_stack _ i j hij,
    fun i j hij ↦ by rw [← he i j]; exact hb.then_stack _ i j hij⟩

end Rounding

section Dyadic

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {C D H : ℝ}

open Finset
variable {K A U V : Frame d} {s t r : Block d}

def level (a : ℝ) : ℤ := ⌊-log |unitEntry a| / log 2⌋

def dyadic (s : Block d) (i : Fin d) := exp (-(level (s i):ℝ) * log 2)

lemma dyadic_round (s : Block d) : Round s (dyadic s) 2 := by
  intro i
  have h : 0 < log 2 := log_pos (by norm_num)
  have h₁ := (le_div_iff₀ h).mp (Int.floor_le (-log |unitEntry (s i)| / log 2))
  have h₂ := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (-log |unitEntry (s i)| / log 2))
  have he : 0 < dyadic s i := exp_pos _
  rw [show unitEntry (dyadic s i) = dyadic s i from if_neg he.ne',abs_of_pos he]
  have h₃ : 0 < |unitEntry (s i)| := abs_pos.mpr (nz _)
  constructor
  · rw [dyadic,← log_le_log_iff h₃ (exp_pos _),log_exp,level]
    linarith only [h₁]
  · rw [← log_le_log_iff he (mul_pos (by norm_num) h₃),dyadic,log_exp,
      Real.log_mul (by norm_num) h₃.ne',level]
    linarith only [h₂]

theorem dyadic_alignment (s r : Block d) :
    Gap (stack r (relative_width s (dyadic r))) s 2 ∧
    Gap s (stack r (relative_width s (dyadic r))) 2 :=
  align_rounding s (dyadic_round r)

end Dyadic

end FlagTiles
end
