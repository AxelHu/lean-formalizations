import Nested.Heads
import Wagers.Capacity

/-! # The dimension lower bound in triangular systems -/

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

section Dimension

open Matrix
variable {Ω A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] {d k j : ℕ}
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {L : Form d (Y × A)}
    {X : Ω → Frame d} {Z : Ω → Block d} {e : Block d} {x : Ω} {q ε : ℝ}
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {b : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
  [StandardBorelSpace A] [Nonempty A] {s : ℝ} {c : ℕ → ℝ}

def info (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (a : Ω → A)
    (Z : Ω → Block d) (h : k ≤ d) :=
  Wagers.channel μ v (fun x ↦ start h (Z x)) a (posterior μ v a)

set_option maxHeartbeats 1500000 in
theorem projection (D : Record μ v T a) (ht : Ergodic T μ) (hz : Measurable Z)
    (hx : BorelFrame X) (hstep : ∀ᵐ x ∂μ, Step L v a T X Z x)
    (hi : ∀ i, Integrable (logs L v a i) μ)
    (hc : ∀ i, (∫ x, logs L v a i x ∂μ) = -e i)
    (he : StrictMono e) (hp : ∀ i, 0 < e i)
    (h : k ≤ d)
    (hI : ∀ i : Fin k, ENNReal.ofReal (c (i.val+1)) ≤ info μ v a Z (Nat.le_trans i.isLt h))
    (hpos : 0 < total e h c) (κ : Kernel Y (Block k)) [IsMarkovKernel κ] :
    ∀ᵐ x ∂μ, Mesh.Lower (κ (v x)) id (total e h c) (start h (Z x)) := by
  haveI : IsMarkovKernel (κ.map (pad h)) := Kernel.IsMarkovKernel.map _ (pad_m h)
  have hh := Wagers.at_rates (c := fun i : Fin k ↦ c (i.val+1)) (B := fun i ↦ Block (i.val+1))
    (proj := take h) (U := target Z h) (Z := trim Z h) D ht (back_m L)
    (disjoint_times hp he h) (fun i ↦ clock_nn hp h _) (separated hp he h)
    (fun i ↦ start_m (Nat.le_trans i.isLt h) hz)
    (fun i ↦ start_m (Nat.le_trans i.isLt h) measurable_id)
    (fun i _ hq hq' ↦ follows ht D.observable D.letter hx hstep hi hc he hp h i hq hq')
    hI hpos (κ.map (pad h))
  filter_upwards [hh] with x hx
  rw [Kernel.map_apply _ (pad_m h)] at hx
  exact unpack h hx

end Dimension

section Sharp

open Matrix
variable {Ω A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] {d k j : ℕ}
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {L : Form d (Y × A)}
    {X : Ω → Frame d} {Z : Ω → Block d} {e : Block d} {x : Ω} {q ε : ℝ}
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {b : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
  [StandardBorelSpace A] [Nonempty A] {s : ℝ} {c : ℕ → ℝ}

lemma critical_positive (he : StrictMono e) (hp : ∀ i, 0 < e i)
    (hs : 0 < s) (htot : s < prefixSum e (le_refl d)) :
    0 < lyapunov e s ∧ lyapunov e s < d := by
  obtain ⟨l,_,h⟩ := locate he.monotone hp hs htot
  exact ⟨lt_of_le_of_lt (Nat.cast_nonneg _) h.lower,h.deficit⟩

theorem sharp (D : Record μ v T a) (ht : Ergodic T μ) (hz : Measurable Z)
    (hx : BorelFrame X) (hstep : ∀ᵐ x ∂μ, Step L v a T X Z x)
    (hi : ∀ i, Integrable (logs L v a i) μ)
    (hc : ∀ i, (∫ x, logs L v a i x ∂μ) = -e i)
    (he : StrictMono e) (hp : ∀ i, 0 < e i)
    (hs : 0 < s) (htot : s < prefixSum e (le_refl d))
    (hI : ∀ (j : ℕ) (_ : 0 < j) (h : j ≤ d),
      ENNReal.ofReal (min s (prefixSum e h)) ≤ info μ v a Z h)
    (hk : 0 < k) (h : k ≤ d) (κ : Kernel Y (Block k)) [IsMarkovKernel κ] :
    ∀ᵐ x ∂μ, Mesh.Lower (κ (v x)) id (min (k:ℝ) (lyapunov e s)) (start h (Z x)) := by
  have hsum := critical_sum h he hp hs htot
  rw [← hsum]
  refine projection D ht hz hx hstep hi hc he hp h ?_ ?_ κ
  · intro i
    rw [bill,price_at e (Nat.le_trans i.isLt h)]
    exact hI _ (Nat.succ_pos _) _
  rw [hsum]
  exact lt_min (Nat.cast_pos.mpr hk) (critical_positive he hp hs htot).1

end Sharp

end Nested
end
