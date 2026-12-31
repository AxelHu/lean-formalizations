import Increments.Loss

/-! # Two checks and their quantitative versions -/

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

section Clock

variable {d j k : ℕ} {e : Block d} {F : ℕ → ℝ≥0∞} {s r : ℝ} {i : Fin d}
open Nested
variable {h : k ≤ d}

def reserve (e : Block d) (h : k ≤ d) (i : Fin d) (L R : ℝ) (n : ℕ) :=
  (clock e h n - clock e h (max n i.val)) * L + clock e h (max n i.val) * R

def toll (e : Block d) (s : ℝ) (F : ℕ → ℝ≥0∞) (h : k ≤ d) (i : Fin d) :=
  Increments.reserve e h i (shortfall e s F i.val) (shortfall e s F (i.val+1)) 0

theorem Costs.debit (H : Costs e F) (he : StrictMono e)
    (h₁ : price e i.val ≤ s) (h₂ : s ≤ price e (i.val+1)) (h : k ≤ d) (n : Fin k) :
    (late e h n - early e h n) * shortfall e s F (n.val+1) ≤
      Increments.reserve e h i (shortfall e s F i.val) (shortfall e s F (i.val+1)) n.val -
      Increments.reserve e h i (shortfall e s F i.val) (shortfall e s F (i.val+1)) (n.val+1) := by
  have hw := (sub_pos.mpr (separated H.positive he h n)).le
  rcases lt_or_ge n.val i.val with hn|hn
  · refine (mul_le_mul_of_nonneg_left (H.left i.isLt.le hn h₁) hw).trans_eq ?_
    rw [late,early,Increments.reserve,Increments.reserve,max_eq_right hn.le,max_eq_right hn]
    ring
  refine (mul_le_mul_of_nonneg_left (H.right (n.isLt.trans_le h) (Nat.succ_le_succ hn) h₂)
    hw).trans_eq ?_
  rw [late,early,Increments.reserve,Increments.reserve,max_eq_left hn,
    max_eq_left (hn.trans (Nat.le_succ _))]
  ring

lemma exhaust (h : k ≤ d) (e : Block d) (i : Fin d) (L R : ℝ) :
    (∑ n : Fin k, (Increments.reserve e h i L R n.val -
      Increments.reserve e h i L R (n.val+1))) = Increments.reserve e h i L R 0 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun n ↦ Increments.reserve e h i L R n - Increments.reserve e h i L R (n+1)),
    Finset.sum_range_sub']
  have h₀ : clock e h k = 0 := dif_neg (lt_irrefl k)
  have h₁ : clock e h (max k i.val) = 0 := dif_neg (not_lt_of_ge (le_max_left _ _))
  simp only [Increments.reserve,h₀,h₁,sub_self,zero_mul,zero_add,sub_zero]

end Clock

section Bounds

variable {d j k : ℕ} {e : Block d} {F : ℕ → ℝ≥0∞} {s r : ℝ} {i : Fin d}
open Nested

theorem Costs.two (H : Costs e F)
    (h₁ : ENNReal.ofReal (price e i.val) ≤ F i.val)
    (h₂ : ENNReal.ofReal s ≤ F (i.val+1)) (h : k ≤ d) :
    ENNReal.ofReal (min s (prefixSum e h)) ≤ F k := by
  rw [← price_at e h]
  rcases Nat.lt_or_ge i.val k with hk|hk
  · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (h₂.trans (H.increasing hk))
  exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (H.on_left i.isLt.le hk h₁)

theorem Costs.single (H : Costs e F) (hj : j ≤ d) (eq : s = price e j)
    (h₁ : ENNReal.ofReal s ≤ F j) (h : k ≤ d) :
    ENNReal.ofReal (min s (prefixSum e h)) ≤ F k := by
  subst s
  rw [← price_at e h]
  rcases le_total k j with hk|hk
  · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (H.on_left hj hk h₁)
  exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (h₁.trans (H.increasing hk))

theorem Costs.transport (H : Costs e F) (he : StrictMono e)
    (h₁ : price e i.val ≤ s) (h₂ : s ≤ price e (i.val+1)) (h : k ≤ d) :
    Nested.total e h (bill e s) - Increments.toll e s F h i ≤
      Nested.total e h (fun j ↦ (F j).toReal) := by
  rw [sub_le_comm,Nested.total,Nested.total,← Finset.sum_sub_distrib,Increments.toll,
    ← exhaust]
  apply Finset.sum_le_sum
  intro n _
  rw [← mul_sub]
  exact H.debit he h₁ h₂ h n

theorem Costs.quantitative (H : Costs e F) (he : StrictMono e)
    (hs : 0 < s) (ht : s < prefixSum e (le_refl d))
    (h₁ : price e i.val ≤ s) (h₂ : s ≤ price e (i.val+1)) (h : k ≤ d) :
    min (k:ℝ) (lyapunov e s) - Increments.toll e s F h i ≤
      Nested.total e h (fun j ↦ (F j).toReal) := by
  rw [← critical_sum h he H.positive hs ht]
  exact H.transport he h₁ h₂ h

end Bounds

end Increments
end
