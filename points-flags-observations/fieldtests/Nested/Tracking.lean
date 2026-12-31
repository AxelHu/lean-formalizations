import Nested.Cesaro
import Nested.Reserve
import Wagers.Segment

/-! # Mean tracking without an integrable condition number -/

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

section Tracking

open Matrix
variable {Ω A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] {d k j : ℕ}
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {L : Form d (Y × A)}
    {X : Ω → Frame d} {Z : Ω → Block d} {e : Block d} {x : Ω} {q ε : ℝ}
variable {b C : ℝ} {Z₀ : Block d} {n : ℕ}

lemma term (hj : j ≤ d) (h : ∀ t : ℕ, Step L v a T X Z (T^[t] x))
    (h₀ : ∀ i : Fin d, i.val < j → Z₀ i = Z x i) {z : Block d}
    (hz : dist z Z₀ < Mesh.depth 1 n)
    (hb : 0 ≤ b) (hl : ∀ i : Fin d, i.val < j → ∀ t,
      -Likelihood.score T (logs L v a i) t x ≤ C+b*t)
    {t : ℕ} (ht : (t:ℝ) ≤ q*n) :
    Wagers.miss T v a (back L) (start hj) (fun x ↦ start hj (Z x)) x z t ≤
      min 1 (allowance C b q (weight (X x).inv) n * weight (X (T^[t] x)).val) := by
  have hδ : 0 ≤ allowance C b q (weight (X x).inv) n :=
    mul_nonneg (exp_pos _).le (weight_nn _)
  apply min_le_min le_rfl
  rw [mul_comm]
  refine (dist_pi_le_iff (mul_nonneg (weight_nn _) hδ)).mpr ?_
  intro i
  exact show_error (h t).first (Fin.castLE hj i)
    (fun i' hi' ↦ internal h h₀ hz hb hl ht i' (lt_of_le_of_lt hi' i.isLt))

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z' : Ω → Block d}

theorem tracking (ht : Ergodic T μ) (hv : Measurable v) (ha : Measurable a)
    (hx : BorelFrame X) (he : ∀ᵐ x ∂μ, Step L v a T X Z x)
    (hi : ∀ i, Integrable (logs L v a i) μ) (hj : j ≤ d)
    (h₀ : ∀ x, ∀ i : Fin d, i.val < j → Z' x i = Z x i)
    (hc : ∀ i : Fin d, i.val < j → -b < ∫ x, logs L v a i x ∂μ)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hd : b*q < 1) :
    Wagers.Tracks μ T v a (back L) Z' (start hj) (fun x ↦ start hj (Z x)) q := by
  intro ε hε
  have hall : ∀ᵐ x ∂μ, ∀ t : ℕ, Step L v a T X Z (T^[t] x) :=
    ae_all_iff.mpr fun t ↦ (ht.toMeasurePreserving.iterate t).quasiMeasurePreserving.ae he
  have hmean := attenuate ht (weight_m hx) (fun _ ↦ weight_nn _) hq hε
  filter_upwards [hall,hmean,reserve ht hv ha hi hj hc] with x h hs hl
  obtain ⟨C,hC⟩ := hl
  filter_upwards [hs _ (decays C (weight (X x).inv) hd)] with n hn
  intro z hz
  apply le_trans _ hn
  refine Finset.sum_le_sum fun t ht ↦ term hj h (h₀ x) hz hb hC ?_
  exact le_trans (Nat.cast_le.mpr (Finset.mem_range.mp ht).le) (Wagers.size_bound hq _)

end Tracking

end Nested
end
