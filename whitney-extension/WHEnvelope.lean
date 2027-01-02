import WHPenalty
import WHMajorant

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

open Real

namespace Selection

def envelope (A : ℕ → Weight) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ⨆ l, (A l).reduced (scale l) (c l) x

/-- Termwise nesting of the weights. We do not nest the quotients. -/
def Nested (A : ℕ → Weight) : Prop :=
  ∀ i j, i ≤ j → ∀ k, (A j).M k ≤ (A i).M k

namespace Allowance
variable {A : ℕ → Weight} {r : ℕ → ℕ} {t c : ℕ → ℝ}

lemma term_le (h : Allowance A r t c) {x : ℝ} (hx : 0 < x) (l : ℕ) :
    (A l).reduced (scale l) (c l) x ≤ envelope A c x := by
  refine le_ciSup (f := fun i => (A i).reduced (scale i) (c i) x) ?_ l
  obtain ⟨m, hm⟩ := exists_nat_gt x
  refine ⟨∑ j ∈ range m, (A j).reduced (scale j) (c j) x,?_⟩
  rintro _ ⟨j,rfl⟩
  by_cases hj : j < m
  · exact single_le_sum (f := fun i => (A i).reduced (scale i) (c i) x)
      (fun i _ => (A i).reduced_nonneg _ _ _) (mem_range.mpr hj)
  have hxl : x ≤ scale j := by
    have h' := show (m:ℝ) ≤ j by exact_mod_cast not_lt.mp hj
    unfold scale
    linarith
  change (A j).reduced (scale j) (c j) x ≤ _
  rw [h.inactive j x hx hxl]
  exact sum_nonneg fun i _ => (A i).reduced_nonneg _ _ _

def roof (h : Allowance A r t c) : Majorant where
  F := envelope A c
  nonneg := fun _ hx => ((A 0).reduced_nonneg _ _ _).trans (h.term_le hx 0)
  one := by
    apply le_antisymm
    · apply ciSup_le
      intro l
      exact (h.inactive l 1 one_pos (by unfold scale; simp)).le
    exact ((A 0).reduced_nonneg _ _ _).trans (h.term_le one_pos 0)
  finite := by
    intro j
    refine ⟨log ((A 0).M j) + c 0, ?_⟩
    intro x hx
    have hterm := (le_max_left _ _).trans (h.term_le hx 0)
    have hz := (A 0).omega_upper hx j
    rw [show scale 0 = 1 by simp [scale], one_mul] at hterm
    linarith

lemma major (h : Allowance A r t c) (l : ℕ) (x : ℝ) (hx : 0 < x) :
    (A l).omegaFn (scale l*x) - c l ≤ h.roof.F x :=
  (le_max_left _ _).trans (h.term_le hx l)

/-- Only increases of the index past r k need separate estimates. -/
lemma roof_le (h : Allowance A r t c) (hA : Nested A)
    (l m : ℕ) {x : ℝ} (hx : 0 < x) (hxm : x ≤ scale m) :
    h.roof.F x ≤ (A l).omegaFn (scale l*x) +
      ∑ j ∈ Finset.Ico (l+1) m, (A j).reduced (scale j) (c j) x := by
  apply ciSup_le
  intro i
  have hs : 0 ≤ ∑ j ∈ Finset.Ico (l+1) m, (A j).reduced (scale j) (c j) x :=
    sum_nonneg fun j _ => (A j).reduced_nonneg _ _ _
  rcases le_or_gt i l with hi|hi
  · apply le_add_of_le_of_nonneg _ hs
    apply ((A i).reduced_le (h.positive i)).trans
    exact (A i).omega_mono (hA i l hi) (mul_pos (scale_pos i) hx)
      (mul_le_mul_of_nonneg_right (scale_mono hi) hx.le)
  apply le_add_of_nonneg_of_le ((A l).omega_nonneg _)
  rcases le_or_gt m i with hmi|hmi
  · exact (h.inactive i x hx (hxm.trans (scale_mono hmi))).trans_le hs
  exact single_le_sum (f := fun j => (A j).reduced (scale j) (c j) x)
    (fun j _ => (A j).reduced_nonneg _ _ _) (Finset.mem_Ico.mpr ⟨hi,hmi⟩)

end Allowance

lemma budget_sum (s : Finset ℕ) : ∑ i ∈ s, budget i ≤ 1 := by
  have h : HasSum budget 1 := by
    have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_right (1/2:ℝ)
    convert hh using 1
    norm_num
  exact (h.summable.sum_le_tsum s (fun _ _ => by unfold budget; positivity)).trans_eq h.tsum_eq

end Selection

end MixedWhitney
