import BoundaryInformation
import LabelledCells
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! ### BandSource -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! The full finite estimate for a grid with boundary words. -/

variable {Ω A B L R X Y D : Type*} [Fintype Ω] [Fintype X] [Fintype Y]

/-- The two coordinate functions are the boundary subwords on the two sides.
All the alphabets can be padded with unused elements. -/
structure Cut (Ω A B L R X Y : Type*) where
  word : Ω → A × B
  left : A → L
  right : B → R
  bad : A × B → Prop
  cell : A × B → X × Y

namespace View

def pair (v : View Ω X Y) (ω : Ω) : X × Y := (v.label ω, v.child ω)

def model (v : View Ω X Y) (i : X × Y) : ℝ := v.target i.1 * v.u i.1 i.2

lemma compare_pair (v : View Ω X Y) (w : Ω → ℝ) (e : Ω → Prop) :
    v.compare w e = distance (basket (keep w e) v.pair) v.model := by
  unfold compare distance
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp [mass, table, basket, pair, model, Prod.mk.injEq]

end View

variable [Fintype A] [Fintype B] [Fintype L] [Fintype R]

namespace Cut
variable (c : Cut Ω A B L R X Y)

def outside (ω : Ω) := c.bad (c.word ω)

def blockInfo (w : Ω → ℝ) : ℝ := info (basket w c.word)

def edgeInfo (w : Ω → ℝ) : ℝ :=
  info (basket (basket w c.word) (Prod.map c.left c.right))

/-- Only the two geometric terms, with the mismatch charged twice. -/
def geometry (w : Ω → ℝ) (v : View Ω X Y) : ℝ :=
  2 * avg w (mark fun ω => v.pair ω ≠ c.cell (c.word ω)) +
  ∑ i, |representative w c.word c.left c.right c.bad c.cell i - v.model i|

theorem bridge {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (v : View Ω X Y) :
    v.compare w c.outside ≤ 3 * (c.geometry w v + (c.blockInfo w - c.edgeInfo w)) := by
  rw [v.compare_pair]
  unfold geometry
  rw [add_right_comm]
  exact word_comparison hw c.word c.left c.right c.bad v.pair c.cell
    (fun i => mul_nonneg (v.ht i.1) (v.hu i.1 i.2))

end Cut

namespace Tree

/-- The excess mass above the target is controlled by a single initial information
gap, two geometric errors and the mass of the union of failures, at every depth. -/
theorem source_bound [Fintype D] (T : Tree Ω X Y)
    (c : ℕ → Cut Ω A B L R X Y) {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {d : ℕ} (hd : 0 < d) (delay : T.delay d (fun j => (c j).outside)) (n : ℕ)
    (b : Ω → D) (cap : D → ℝ) (tests : D → T.Test)
    (last : ∀ i ω, (tests i).value n ((T.v n).label ω) = if b ω = i then 1 else 0)
    (first : ∀ i, avg w (fun ω => (tests i).value 0 ((T.v 0).label ω)) ≤ cap i)
    {f : ℕ → ℝ} {top : ℝ} (hf : Monotone f) (hub : ∀ j, f j ≤ top)
    (lower : ∀ j < n, f j ≤ (c j).edgeInfo w)
    (upper : ∀ j < n, (c j).blockInfo w ≤ f (d+j)) :
    overflow (basket w b) cap ≤
    6 * ((∑ j ∈ Finset.range n, (c j).geometry w (T.v j)) + d * (top - f 0)) +
      (2 * d + 1) * avg w (mark (failed (fun j => (c j).outside) n)) := by
  refine T.estimate hw hd delay n b cap tests last first hf hub
    (err := fun j => (c j).geometry w (T.v j)) ?_
  intro j hj
  exact ((c j).bridge hw (T.v j)).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sub_le_sub (upper j hj) (lower j hj))) (by norm_num))

end Tree

end BandEnergy
end

/-! ### BandEvent -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! From a mass envelope to arbitrary finite target events. -/

variable {D : Type*} [Fintype D]

lemma recover {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p ≤ 2 * q + 2 * max (Real.sqrt p - Real.sqrt q) 0 ^ 2 := by
  rcases le_total p q with h | h
  · linarith only [h, hq, sq_nonneg (max (Real.sqrt p - Real.sqrt q) 0)]
  · rw [max_eq_left (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
    have sq := sq_nonneg (Real.sqrt p - 2 * Real.sqrt q)
    rw [sub_sq, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq] at sq
    rw [sub_sq, Real.sq_sqrt hp, Real.sq_sqrt hq]
    linarith only [sq]

theorem finite_event {p q : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (U : Finset D) :
    (∑ i ∈ U, p i) ≤ 2 * (∑ i ∈ U, q i) + 2 * overflow p q := by
  have h := Finset.sum_le_sum (s := U) fun i _ => recover (hp i) (hq i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
    fun i _ _ => sq_nonneg _

theorem large_cells {p q : D → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (U : Finset D) (high : ∀ i ∈ U, 4 * q i ≤ p i) :
    (∑ i ∈ U, p i) ≤ 4 * overflow p q := by
  have h := Finset.sum_le_sum (s := U) high
  rw [← Finset.mul_sum] at h
  linarith only [h, finite_event hp hq U]

end BandEnergy
end

/-! ### BandRing -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! Extend a uniform grid estimate to absolute continuity.
The comparison measure can be restricted to a fixed bounded target box. -/

open MeasureTheory MeasurableSpace
open scoped ENNReal symmDiff

variable {α : Type*} [m : MeasurableSpace α]
variable {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem from_ring {C : Set (Set α)} (hC : IsSetRing C)
    (covers : ∃ D : Set (Set α), D.Countable ∧ D ⊆ C ∧ (μ + ν) (⋃₀ D)ᶜ = 0)
    (gen : m = generateFrom C)
    (control : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
        ∀ s ∈ C, μ.real s ≤ K * ν.real s + ε) :
    μ ≪ ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hzero
  by_contra h
  have hμ : 0 < μ.real s := ENNReal.toReal_pos h (measure_ne_top μ s)
  have hν : ν.real s = 0 := by simp [Measure.real, hzero]
  obtain ⟨K, hK, bound⟩ := control (μ.real s / 2) (by positivity)
  let δ := μ.real s / 2 / (K+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t, ht, close⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC covers gen hs
      (ENNReal.ofReal_pos.mpr hδ)
  have htm : MeasurableSet t := by
    rw [gen]
    exact measurableSet_generateFrom ht
  have hclose : (μ+ν).real (t ∆ s) < δ := by
    have h' := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top close
    rwa [ENNReal.toReal_ofReal hδ.le] at h'
  have split : (μ+ν).real (t ∆ s) = μ.real (t ∆ s) + ν.real (t ∆ s) := by
    rw [Measure.real, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _)]
    rfl
  rw [split] at hclose
  have nearμ := abs_measureReal_sub_le_measureReal_symmDiff
    (htm.nullMeasurableSet (μ := μ)) hs.nullMeasurableSet
  have nearν := abs_measureReal_sub_le_measureReal_symmDiff
    (htm.nullMeasurableSet (μ := ν)) hs.nullMeasurableSet
  have left : μ.real s - μ.real t < δ := by
    have ht' := (neg_le_abs _).trans nearμ
    have pos : 0 ≤ ν.real (t ∆ s) := ENNReal.toReal_nonneg
    linarith only [ht', hclose, pos]
  have right : ν.real t < δ := by
    have ht' := (le_abs_self _).trans nearν
    have pos : 0 ≤ μ.real (t ∆ s) := ENNReal.toReal_nonneg
    linarith only [ht', hclose, pos, hν]
  have eq : δ * (K+1) = μ.real s / 2 :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [eq, bound t ht, left, mul_le_mul_of_nonneg_left right.le hK]

end BandEnergy
end

/-! ### BandConclusion -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! Finite data for a single test set. Alphabets and the number of levels can
depend on the test. In the application the sample space is the finite common
refinement of the observed cells and all finite words used in the test. -/

open MeasureTheory MeasurableSpace

structure Experiment (p volume scale ε : ℝ) where
  Ω : Type
  X : Type
  Y : Type
  D : Type
  A : Type
  B : Type
  L : Type
  R : Type
  [samples : Fintype Ω]
  [labels : Fintype X]
  [children : Fintype Y]
  [cells : Fintype D]
  [leftWords : Fintype A]
  [rightWords : Fintype B]
  [leftEdges : Fintype L]
  [rightEdges : Fintype R]
  w : Ω → ℝ
  hw : ∀ ω, 0 ≤ w ω
  T : Tree Ω X Y
  c : ℕ → Cut Ω A B L R X Y
  n : ℕ
  d : ℕ
  hd : 0 < d
  visible : T.delay d (fun j => (c j).outside)
  b : Ω → D
  chosen : Finset D
  mass : p = ∑ i ∈ chosen, basket w b i
  cap : D → ℝ
  hcap : ∀ i, 0 ≤ cap i
  size : ∑ i ∈ chosen, cap i ≤ scale * volume
  tests : D → T.Test
  last : ∀ i ω, (tests i).value n ((T.v n).label ω) = if b ω = i then 1 else 0
  first : ∀ i, avg w (fun ω => (tests i).value 0 ((T.v 0).label ω)) ≤ cap i
  f : ℕ → ℝ
  top : ℝ
  mono : Monotone f
  upperBound : ∀ j, f j ≤ top
  lower : ∀ j < n, f j ≤ (c j).edgeInfo w
  upper : ∀ j < n, (c j).blockInfo w ≤ f (d+j)
  grid : 36 * (∑ j ∈ Finset.range n, (c j).geometry w (T.v j)) ≤ ε
  gap : 36 * d * (top - f 0) ≤ ε
  rare : 6 * (2 * d + 1) * avg w (mark (failed (fun j => (c j).outside) n)) ≤ ε

attribute [instance] Experiment.samples Experiment.labels Experiment.children Experiment.cells
  Experiment.leftWords Experiment.rightWords Experiment.leftEdges Experiment.rightEdges

theorem Experiment.bound {p volume scale ε : ℝ} (E : Experiment p volume scale ε) :
    p ≤ 2 * scale * volume + ε := by
  have h := E.T.source_bound E.c E.hw E.hd E.visible E.n E.b E.cap E.tests
    E.last E.first E.mono E.upperBound E.lower E.upper
  have k := finite_event (basket_pos E.hw E.b) E.hcap E.chosen
  linarith only [h, k, E.mass, E.size, E.grid, E.gap, E.rare]

/-- The scale is chosen before the test set. The three costs are controlled
separately: geometry, a remaining information gap, and a union of failures. -/
theorem source_ac {α : Type*} [m : MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C : Set (Set α)} (hC : IsSetRing C)
    (covers : ∃ D : Set (Set α), D.Countable ∧ D ⊆ C ∧ (μ + ν) (⋃₀ D)ᶜ = 0)
    (gen : m = generateFrom C)
    (grid : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ C,
      Nonempty (Experiment (μ.real s) (ν.real s) K ε)) :
    μ ≪ ν := by
  apply from_ring hC covers gen
  intro ε hε
  obtain ⟨K, hK, h⟩ := grid ε hε
  refine ⟨2*K, by positivity, ?_⟩
  intro s hs
  obtain ⟨E⟩ := h s hs
  exact E.bound

end BandEnergy
end
