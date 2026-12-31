import Nested.Decoder

/-! # The worst shortfall at the crossing of the two prices -/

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

section Ledger

variable {d k j : ℕ} {e : Block d} {F : ℕ → ℝ≥0∞} {s r : ℝ}

structure Costs (e : Block d) (F : ℕ → ℝ≥0∞) : Prop where
  positive : ∀ i, 0 < e i
  zero : F 0 = 0
  increasing : Monotone F
  upper : ∀ i : Fin d, F (i.val+1) ≤ F i.val + ENNReal.ofReal (e i)

lemma before_zero (e : Block d) : Nested.price e 0 = 0 := by
  rw [Nested.price_at _ (Nat.zero_le _)]
  simp [prefixSum]

theorem Costs.nonnegative (h : Costs e F) (j : ℕ) : 0 ≤ Nested.price e j :=
  (before_zero e).symm.trans_le (Nested.price_increasing h.positive (Nat.zero_le _))

theorem Costs.bound (h : Costs e F) (hk : k ≤ d) :
    F k ≤ ENNReal.ofReal (Nested.price e k) := by
  induction k with
  | zero => rw [h.zero]; exact zero_le _
  | succ k ih =>
    let i : Fin d := ⟨k,hk⟩
    rw [Nested.price_next e i,ENNReal.ofReal_add (h.nonnegative _) (h.positive _).le]
    exact (h.upper i).trans (add_le_add (ih (Nat.le_of_succ_le hk)) le_rfl)

lemma Costs.finite (h : Costs e F) (hk : k ≤ d) : F k ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.bound hk)

def shortfall (e : Block d) (s : ℝ) (F : ℕ → ℝ≥0∞) (j : ℕ) :=
  min s (Nested.price e j) - (F j).toReal

def deficit (e : Block d) (F : ℕ → ℝ≥0∞) (j : ℕ) :=
  Nested.price e j - (F j).toReal

lemma Costs.paid (h : Costs e F) (hk : k ≤ d) : (F k).toReal ≤ Nested.price e k := by
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.bound hk)).trans_eq
  exact ENNReal.toReal_ofReal (h.nonnegative _)

theorem Costs.loss (h : Costs e F) (hjk : j ≤ k) (hk : k ≤ d) :
    deficit e F j ≤ deficit e F k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hks : k ≤ d := Nat.le_of_succ_le hk
    refine (ih hks).trans ?_
    let i : Fin d := ⟨k,hk⟩
    have hi := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨h.finite hks,ENNReal.ofReal_ne_top⟩) (h.upper i)
    rw [ENNReal.toReal_add (h.finite hks) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (h.positive i).le] at hi
    change deficit e F i.val ≤ deficit e F (i.val+1)
    rw [deficit,deficit,Nested.price_next]
    linarith only [hi]

end Ledger

section Peaks

variable {d j k : ℕ} {e : Block d} {F : ℕ → ℝ≥0∞} {s r : ℝ} {i : Fin d}

theorem Costs.left (h : Costs e F) (hk : k ≤ d) (hj : j ≤ k) (hs : Nested.price e k ≤ s) :
    shortfall e s F j ≤ shortfall e s F k := by
  have h₀ := (Nested.price_increasing h.positive hj).trans hs
  rw [shortfall,shortfall,min_eq_right hs,min_eq_right h₀]
  exact h.loss hj hk

theorem Costs.right (h : Costs e F) (hk : k ≤ d) (hj : j ≤ k) (hs : s ≤ Nested.price e j) :
    shortfall e s F k ≤ shortfall e s F j := by
  have h₀ := hs.trans (Nested.price_increasing h.positive hj)
  rw [shortfall,shortfall,min_eq_left hs,min_eq_left h₀]
  exact sub_le_sub_left (ENNReal.toReal_mono (h.finite hk) (h.increasing hj)) _

def peak (e : Block d) (s : ℝ) (F : ℕ → ℝ≥0∞) (i : Fin d) :=
  max (shortfall e s F i.val) (shortfall e s F (i.val+1))

theorem Costs.peak (h : Costs e F) (h₁ : Nested.price e i.val ≤ s)
    (h₂ : s ≤ Nested.price e (i.val+1)) (hk : k ≤ d) :
    shortfall e s F k ≤ Increments.peak e s F i := by
  rcases Nat.lt_or_ge i.val k with hx|hx
  · exact (h.right hk hx h₂).trans (le_max_right _ _)
  exact (h.left i.isLt.le hx h₁).trans (le_max_left _ _)

theorem Costs.maximum (h : Costs e F) (h₁ : Nested.price e i.val ≤ s)
    (h₂ : s ≤ Nested.price e (i.val+1)) :
    IsGreatest (shortfall e s F '' Iic d) (Increments.peak e s F i) := by
  constructor
  · rcases le_total (shortfall e s F i.val) (shortfall e s F (i.val+1)) with hl|hl
    · exact ⟨_,i.isLt,(max_eq_right hl).symm⟩
    exact ⟨_,i.isLt.le,(max_eq_left hl).symm⟩
  rintro _ ⟨j,hj,rfl⟩
  exact h.peak h₁ h₂ hj

theorem Costs.on_left (h : Costs e F) (hk : k ≤ d) (hjk : j ≤ k)
    (h₁ : ENNReal.ofReal (Nested.price e k) ≤ F k) :
    ENNReal.ofReal (Nested.price e j) ≤ F j := by
  have h₀ := ENNReal.toReal_mono (h.finite hk) h₁
  rw [ENNReal.toReal_ofReal (h.nonnegative _)] at h₀
  have he : Nested.price e j ≤ (F j).toReal := by
    have hx := h.loss hjk hk
    unfold deficit at hx
    linarith only [hx,h₀]
  exact (ENNReal.ofReal_le_ofReal he).trans_eq
    (ENNReal.ofReal_toReal (h.finite (hjk.trans hk)))

end Peaks

end Increments
end
