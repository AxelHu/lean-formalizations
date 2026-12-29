import ReadingStop
import ReadingDimension

/-! Stability of the probability of seeing a large ball under a change
of reading which is uniformly small on the source. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ENNReal
namespace Critical.Fine

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g : X → ℝ}

omit [IsFiniteMeasure μ] in
theorem push {A : Set ℝ} (hf : Measurable f) (ha : MeasurableSet A) :
    (μ.map f).real A = μ.real (f ⁻¹' A) := by
  rw [Measure.real,Measure.map_apply hf ha]
  rfl

theorem real_mono {A B : Set X} (h : ∀ᵐ x ∂μ, x ∈ A → x ∈ B) :
    μ.real A ≤ μ.real B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem shift_mass {r t d : ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, dist (f y) (f x) ≤ r → dist (g y) (g x) ≤ t) :
    (μ.map f).real (heavy (μ.map f) r d) ≤ (μ.map g).real (heavy (μ.map g) t d) := by
  rw [push hf (heavy_m _ _ _),push hg (heavy_m _ _ _)]
  apply real_mono
  filter_upwards [h] with x hx
  intro hx'
  refine lt_of_lt_of_le (show d < mass (μ.map f) (f x) r from hx') ?_
  change mass (μ.map f) (f x) r ≤ mass (μ.map g) (g x) t
  rw [mass,mass,push hf measurableSet_closedBall,push hg measurableSet_closedBall]
  apply real_mono
  filter_upwards [hx] with y hy
  exact fun a => mem_closedBall.mpr (hy (mem_closedBall.mp a))

def view (f : X → ℝ) (a : ℝ) (n : ℕ) (x : X) := (f x-a)/zoom n

theorem shift_view {r d a : ℝ} {n m : ℕ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, dist (view f a n x) (g x) ≤ zoom m) :
    (μ.map f).real (heavy (μ.map f) (2*(2*r*zoom (n+m))) d) ≤
      (μ.map g).real (heavy (μ.map g) ((4*r+2)*zoom m) d) := by
  apply shift_mass hf hg
  filter_upwards [h] with x hx
  filter_upwards [h] with y hy
  intro p
  have diff : dist (view f a n y) (view f a n x) ≤ 4*r*zoom m := by
    rw [Real.dist_eq,view,view,← sub_div,sub_sub_sub_cancel_right,
      abs_div,abs_of_pos (zoom_pos n),div_le_iff₀ (zoom_pos n),← Real.dist_eq]
    rw [zoom_add] at p
    linarith only [p]
  linarith only [dist_triangle (g y) (view f a n y) (g x),
    dist_triangle (view f a n y) (view f a n x) (g x),
    dist_comm (g y) (view f a n y),hx,hy,diff]

end Critical.Fine

namespace Critical.Cantor.Fibre
open Tree Quad Walk Critical.Fine

variable {K : Set Point} {p : ℝ} {g : Point → ℝ}

def readAt (μ : Measure Point) (g : Point → ℝ) (w : Path) := μ.map (g ∘ word w)

theorem read_event {S : Set ℝ} {μ : Measure Point}
    (mg : Measurable g) (ms : MeasurableSet S) (w : Path) :
    (readAt μ g w).real S = event μ (g ⁻¹' S) w :=
  push (mg.comp (word_cont w).measurable) ms

theorem event_one (k : Attractor K) (hp : Range p) {S : Set Point} {w : Path}
    (h : ∀ x ∈ K, word w x ∈ S) : event (source k hp) S w = 1 := by
  refine le_antisymm measureReal_le_one ?_
  rw [← probReal_univ (μ := source k hp)]
  exact real_mono ((source_full k hp).mono fun x hx _ => h x hx)

theorem event_empty (k : Attractor K) (hp : Range p) {S : Set Point} {w : Path}
    (h : ∀ x ∈ K, word w x ∉ S) : event (source k hp) S w = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  rw [← measureReal_empty (μ := source k hp)]
  exact real_mono ((source_full k hp).mono fun x hx a => (h x hx a).elim)

end Critical.Cantor.Fibre
end
