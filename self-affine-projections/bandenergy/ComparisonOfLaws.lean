import CommonTarget
import SourceAbsoluteContinuity

/-! ### BandCouple -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-!
Only the coarsest cell is compared in the coupling. The error for each
process is paid separately, and its accessible words may be different.
-/

variable {Ω X X' Y D : Type*} [Fintype Ω] [Fintype X] [Fintype X'] [Fintype Y]

theorem couple_initial {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (a b : Ω → D) {f : D → ℝ} (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1) :
    |avg w (fun ω => f (a ω)) - avg w (fun ω => f (b ω))| ≤
      avg w (mark (fun ω => a ω ≠ b ω)) := by
  unfold avg
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw ω)]
  refine mul_le_mul_of_nonneg_left ?_ (hw ω)
  by_cases e : a ω = b ω
  · simp [mark, e]
  · rw [mark, if_pos e]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hf _)).trans (hf' _),
      (sub_le_self _ (hf _)).trans (hf' _)⟩

/-- The information bounds can vary on the successive cuts. -/
structure Budget (T : Tree Ω X Y) (w : Ω → ℝ) (n : ℕ) where
  A : Type
  B : Type
  L : Type
  R : Type
  [prefixes : Fintype A]
  [suffixes : Fintype B]
  [lefts : Fintype L]
  [rights : Fintype R]
  c : ℕ → Cut Ω A B L R X Y
  d : ℕ
  hd : 0 < d
  delay : T.delay d (fun j => (c j).outside)
  f : ℕ → ℝ
  top : ℝ
  mono : Monotone f
  bounded : ∀ j, f j ≤ top
  lower : ∀ j < n, f j ≤ (c j).edgeInfo w
  upper : ∀ j < n, (c j).blockInfo w ≤ f (d+j)

attribute [instance] Budget.prefixes Budget.suffixes Budget.lefts Budget.rights

variable {T : Tree Ω X Y} {T' : Tree Ω X' Y} {S : Scheme D Y}
variable {w : Ω → ℝ} {n : ℕ}

def Budget.cost (b : Budget T w n) : ℝ :=
  6 * ((∑ j ∈ Finset.range n, (b.c j).geometry w (T.v j)) + b.d * (b.top - b.f 0)) +
      (2 * b.d + 1) * avg w (mark (failed (fun j => (b.c j).outside) n))

theorem Budget.test (b : Budget T w n) (P : Reading T S) (hw : ∀ ω, 0 ≤ w ω)
    (mass : ∑ ω, w ω = 1) {f : D → ℝ} (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1) :
    |avg w (fun ω => f (P.value n ω)) - avg w (fun ω => S.back n f (P.value 0 ω))| ≤
      2 * Real.sqrt b.cost := by
  apply (P.stability hw mass b.hd b.delay n hf hf').trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (T.error_control b.c hw b.d n b.mono b.bounded b.lower b.upper)) (by norm_num)

theorem couple (P : Reading T S) (Q : Reading T' S)
    (b : Budget T w n) (b' : Budget T' w n) (hw : ∀ ω, 0 ≤ w ω)
    (mass : ∑ ω, w ω = 1) {f : D → ℝ} (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1) :
    |avg w (fun ω => f (P.value n ω)) - avg w (fun ω => f (Q.value n ω))| ≤
      2 * Real.sqrt b.cost + 2 * Real.sqrt b'.cost +
        avg w (mark (fun ω => P.value 0 ω ≠ Q.value 0 ω)) := by
  have a := abs_le.mp (b.test P hw mass hf hf')
  have r := abs_le.mp (b'.test Q hw mass hf hf')
  have s := abs_le.mp (couple_initial hw (P.value 0) (Q.value 0)
    (S.back_pos hf n) (S.back_le hf' n))
  apply abs_le.mpr
  constructor <;> linarith only [a.1, a.2, r.1, r.2, s.1, s.2]

end BandEnergy
end

/-! ### BandBorel -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! Passage from the finite coupling on a generating ring to all measurable tests. -/

open MeasureTheory MeasurableSpace
open scoped ENNReal symmDiff

/-- A finite model for the two probabilities of one test set. One may take
the common refinement of all observed cells and finite word partitions. -/
structure CoupledTest (p q error : ℝ) where
  Ω : Type
  X : Type
  X' : Type
  Y : Type
  D : Type
  [samples : Fintype Ω]
  [leftLabels : Fintype X]
  [rightLabels : Fintype X']
  [children : Fintype Y]
  w : Ω → ℝ
  hw : ∀ ω, 0 ≤ w ω
  mass : ∑ ω, w ω = 1
  n : ℕ
  left : Tree Ω X Y
  right : Tree Ω X' Y
  S : Scheme D Y
  P : Reading left S
  Q : Reading right S
  b : Budget left w n
  b' : Budget right w n
  f : D → ℝ
  hf : ∀ i, 0 ≤ f i
  hf' : ∀ i, f i ≤ 1
  first : p = avg w (fun ω => f (P.value n ω))
  second : q = avg w (fun ω => f (Q.value n ω))
  bound : 2 * Real.sqrt b.cost + 2 * Real.sqrt b'.cost +
    avg w (mark (fun ω => P.value 0 ω ≠ Q.value 0 ω)) ≤ error

attribute [instance] CoupledTest.samples CoupledTest.leftLabels
    CoupledTest.rightLabels CoupledTest.children

theorem CoupledTest.compare {p q error : ℝ} (e : CoupledTest p q error) :
    |p-q| ≤ error := by
  rw [congrArg₂ (fun a b : ℝ => a-b) e.first e.second]
  exact (couple e.P e.Q e.b e.b' e.hw e.mass e.hf e.hf').trans e.bound

variable {α : Type*} [m : MeasurableSpace α]
variable {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem all_events {C : Set (Set α)} (hC : IsSetRing C)
    (covers : ∃ D : Set (Set α), D.Countable ∧ D ⊆ C ∧ (μ + ν) (⋃₀ D)ᶜ = 0)
    (gen : m = generateFrom C) {error : ℝ}
    (control : ∀ s ∈ C, |μ.real s - ν.real s| ≤ error)
    (s : Set α) (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ error := by
  by_contra! h
  let δ := |μ.real s - ν.real s| - error
  have hδ : 0 < δ := sub_pos.mpr h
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
  have pt := abs_le.mp (control t ht)
  have a := abs_le.mp nearμ
  have b := abs_le.mp nearν
  unfold δ at hclose
  rcases le_total (ν.real s) (μ.real s) with pos | neg
  · rw [abs_of_nonneg (sub_nonneg.mpr pos)] at hclose
    linarith only [pt.2, a.1, b.2, hclose]
  · rw [abs_of_nonpos (sub_nonpos.mpr neg)] at hclose
    linarith only [pt.1, a.2, b.1, hclose]

/-- The convention here is the supremum over events. The full variation norm
for two probability measures is twice that supremum. -/
theorem coupled_events {C : Set (Set α)} (hC : IsSetRing C)
    (covers : ∃ D : Set (Set α), D.Countable ∧ D ⊆ C ∧ (μ + ν) (⋃₀ D)ᶜ = 0)
    (gen : m = generateFrom C) {error : ℝ}
    (model : ∀ s ∈ C, Nonempty (CoupledTest (μ.real s) (ν.real s) error))
    (s : Set α) (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ error := by
  apply all_events hC covers gen _ s hs
  intro t ht
  obtain ⟨e⟩ := model t ht
  exact e.compare

end BandEnergy
end
