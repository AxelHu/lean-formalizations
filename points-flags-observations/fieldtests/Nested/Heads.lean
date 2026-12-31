import Nested.Tracking
import Nested.Times

/-! # Padding an initial projection and tracking each smaller one -/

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

section Extend

variable {d k : ℕ} {e : Block d} {s D : ℝ} {l : Fin d}

def pad (_ : k ≤ d) (z : Block k) : Block d :=
  fun i ↦ if hi : i.val < k then z ⟨i.val,hi⟩ else 0

lemma head_pad (h : k ≤ d) (z : Block k) :
    start h (pad h z) = z := by
  funext i
  exact dif_pos i.isLt

lemma agree (h : k ≤ d) (z : Block d) (i : Fin d) (hi : i.val < k) :
    pad h (start h z) i = z i := by
  unfold pad
  rw [dif_pos hi]
  rfl

lemma pad_m (h : k ≤ d) : Measurable (pad h) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i.val < k
  · simp only [pad,dif_pos hi]
    exact measurable_pi_apply _
  simp only [pad,dif_neg hi]
  exact measurable_const

lemma contract (h : k ≤ d) (z w : Block k) : dist (pad h z) (pad h w) ≤ dist z w := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  by_cases hi : i.val < k
  · simp only [pad,dif_pos hi]
    exact ((dist_pi_le_iff dist_nonneg).mp (le_refl (dist z w))) _
  simp only [pad,dif_neg hi,dist_self,dist_nonneg]

theorem unpack (h : k ≤ d) {ρ : Measure (Block k)} {z : Block k}
    (hl : Mesh.Lower (ρ.map (pad h)) id D (pad h z)) : Mesh.Lower ρ id D z := by
  intro s hs
  filter_upwards [hl s hs] with r hr
  change ρ.map (pad h) (ball (pad h z) r) ≤ _ at hr
  rw [Measure.map_apply (pad_m h) measurableSet_ball] at hr
  refine le_trans (measure_mono ?_) hr
  exact fun u hu ↦ (contract h u z).trans_lt hu

end Extend

section Heads

open Matrix
variable {Ω A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] {d k j : ℕ}
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {L : Form d (Y × A)}
    {X : Ω → Frame d} {Z : Ω → Block d} {e : Block d} {x : Ω} {q ε : ℝ}
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {b : ℝ}

def trim (Z : Ω → Block d) (hk : k ≤ d) (x : Ω) := pad hk (start hk (Z x))

def take (h : k ≤ d) (i : Fin k) : Block d → Block (i.val+1) :=
  start (Nat.le_trans i.isLt h)

def target (Z : Ω → Block d) (h : k ≤ d) (i : Fin k) (x : Ω) := take h i (Z x)

theorem follows (ht : Ergodic T μ) (hv : Measurable v) (ha : Measurable a)
    (hx : BorelFrame X) (hstep : ∀ᵐ x ∂μ, Step L v a T X Z x)
    (hi : ∀ i, Integrable (logs L v a i) μ)
    (hc : ∀ i, (∫ x, logs L v a i x ∂μ) = -e i)
    (he : StrictMono e) (hp : ∀ i, 0 < e i)
    (h : k ≤ d) (i : Fin k) (hq : 0 < q) (hq' : q < late e h i) :
    Wagers.Tracks μ T v a (back L) (trim Z h) (take h i) (target Z h i) q := by
  rw [late_eq,← one_div] at hq'
  have hh := (lt_div_iff₀ (hp _)).mp hq'
  obtain ⟨b,hb,hb'⟩ := exists_between ((lt_div_iff₀' hq).mpr hh)
  refine tracking ht hv ha hx hstep hi (Nat.le_trans i.isLt h) ?_ ?_
    ((hp _).trans hb).le hq.le ((lt_div_iff₀ hq).mp hb')
  · intro x j hj
    exact agree h _ _ (Nat.lt_of_lt_of_le hj i.isLt)
  intro j hj
  rw [hc]
  exact neg_lt_neg ((he.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ hj))).trans_lt hb)

end Heads

end Nested
end
