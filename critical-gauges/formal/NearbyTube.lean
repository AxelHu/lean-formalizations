import NearbyTangent

/-! A common radius for a stopped product and its descendants. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff ENNReal NNReal
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre Tree Critical.Fine

variable {data : Params}

def readAt (data : Params) (μ : Measure Point) (g : Point → ℝ) (w : Path) :=
  μ.map (g ∘ act data w)

theorem read_event {S : Set ℝ} {μ : Measure Point} {g : Point → ℝ}
    (mg : Measurable g) (ms : MeasurableSet S) (w : Path) :
    (readAt data μ g w).real S = event data μ (g ⁻¹' S) w :=
  push (mg.comp (act_continuous data w).measurable) ms

def BoundedReading (data : Params) (K : Set Point) (g : Point → ℝ) (R : ℝ) :=
  4 ≤ R ∧ ∀ ⦃n w⦄, Stop data n w → ∀ x ∈ K,
    dist (g (act data w x)) (g (act data w 0)) ≤ R*zoom n/4

def tube (data : Params) (g : Point → ℝ) (w : Path) (n : ℕ) (R : ℝ) :=
  closedBall (g (act data w 0)) (R*zoom n)

variable {K : Set Point} {p : ℝ} {g : Point → ℝ} {R : ℝ}
  {w v : Path} {n m N : ℕ}

theorem bounded_of_lip (k : Small data) {L : ℝ} (pl : 0 ≤ L)
    (lip : ∀ x ∈ k.limitSet, ∀ y ∈ k.limitSet, dist (g x) (g y) ≤ L * dist x y) :
    BoundedReading data k.limitSet g (36*L+4) := by
  refine ⟨by linarith,?_⟩
  intro n w hw x hx
  have a := lip _ (k.maps w hx) _ (k.maps w k.start)
  linarith only [a,mul_le_mul_of_nonneg_left (width_bound k hw hx) pl,zoom_pos n]

theorem BoundedReading.positive (h : BoundedReading data K g R) : 0 < R := by
  linarith only [h.1]

theorem BoundedReading.full (k : Small data) (h : BoundedReading data k.limitSet g R) (hp : Range p)
    (fg : Measurable g) (hw : Stop data n w) :
    ∀ᵐ y ∂readAt data (source k hp) g w, y ∈ closedBall (g (act data w 0)) (R*zoom n/4) := by
  apply (ae_map_iff (fg.comp (act_continuous data w).measurable).aemeasurable
    (p := fun y => y ∈ closedBall (g (act data w 0)) (R*zoom n/4))
    measurableSet_closedBall).mpr
  exact (source_full k hp).mono fun x hx => mem_closedBall.mpr (h.2 hw x hx)

theorem BoundedReading.enclose (h : BoundedReading data K g R) (hw : Stop data n w)
    (step : n ≤ N) {x : Point} (hx : x ∈ K) :
    closedBall (g (act data w x)) (zoom N) ⊆ tube data g w n R := by
  intro z hz
  have a := mul_le_mul_of_nonneg_right h.1 (zoom_pos n).le
  exact mem_closedBall.mpr ((dist_triangle z (g (act data w x)) (g (act data w 0))).trans
    (by linarith only [a,mem_closedBall.mp hz,zoom_mono step,h.2 hw x hx,zoom_pos n]))

theorem BoundedReading.inside (h : BoundedReading data K g R) (small : zoom m ≤ 1/4)
    {y : ℝ} (hy : y ∈ closedBall (g (act data w 0)) (R*zoom n/4)) :
    closedBall y (2*R*zoom (n+m)) ⊆ tube data g w n R := by
  intro z hz
  have b := mul_le_mul_of_nonneg_left small (mul_nonneg h.positive.le (zoom_pos n).le)
  have a := mem_closedBall.mp hz
  rw [zoom_add] at a
  exact mem_closedBall.mpr ((dist_triangle z y (g (act data w 0))).trans
    (by linarith only [a,b,mem_closedBall.mp hy, mul_nonneg h.positive.le (zoom_pos n).le]))

theorem BoundedReading.nest (k : Small data) (h : BoundedReading data k.limitSet g R)
    (hw : Stop data n w) (ext : w <+: v) (small : zoom m ≤ 1/4) :
    tube data g v (n+m) R ⊆ tube data g w n R := by
  obtain ⟨a,rfl⟩ := ext
  have c : g (act data (w++a) 0) ∈ closedBall (g (act data w 0)) (R*zoom n/4) := by
    rw [compose]
    exact mem_closedBall.mpr (h.2 hw _ (k.maps a k.start))
  exact (closedBall_subset_closedBall (show R * zoom (n+m) ≤ 2*R*zoom (n+m) by
    linarith only [mul_pos h.positive (zoom_pos (n+m))])).trans (h.inside small c)

theorem BoundedReading.cover (h : BoundedReading data K g R)
    (hw : Stop data n w) {x : Point} (hx : x ∈ K) :
    tube data g w n R ⊆ closedBall (g (act data w x)) (2*R*zoom n) := by
  intro z hz
  have a := h.2 hw _ hx
  rw [dist_comm] at a
  apply mem_closedBall.mpr
  linarith only [a,mem_closedBall.mp hz,mul_pos h.positive (zoom_pos n),
    dist_triangle z (g (act data w 0)) (g (act data w x))]

end Critical.Cantor.Near
end
