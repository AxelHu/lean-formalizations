import ReadingTangent

/-! A cylinder and its descendants in a fixed enlarged ball. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
namespace Critical.Cantor.Fibre
open Tree Quad Walk Critical.Fine

def BoundedReading (K : Set Point) (g : Point → ℝ) (R : ℝ) :=
  4 ≤ R ∧ ∀ ⦃n w⦄, Stop n w → ∀ x ∈ K,
    dist (g (word w x)) (g (word w 0)) ≤ R*zoom n/4

def tube (g : Point → ℝ) (w : Path) (n : ℕ) (R : ℝ) :=
  closedBall (g (word w 0)) (R*zoom n)

variable {K : Set Point} {p : ℝ} {g : Point → ℝ} {R : ℝ}
  {w v : Path} {n m N : ℕ}

theorem bounded_of_lip (k : Attractor K) {L : ℝ} (pl : 0 ≤ L)
    (lip : ∀ x ∈ K, ∀ y ∈ K, dist (g x) (g y) ≤ L * dist x y) :
    BoundedReading K g (36*L+4) := by
  refine ⟨by linarith,?_⟩
  intro n w hw x hx
  have a := lip _ (k.in_word w hx) _ (k.in_word w k.start)
  linarith only [a,mul_le_mul_of_nonneg_left (width_bound k hw hx) pl,zoom_pos n]

theorem BoundedReading.positive (h : BoundedReading K g R) : 0 < R := by
  linarith only [h.1]

theorem BoundedReading.full (h : BoundedReading K g R) (k : Attractor K) (hp : Range p)
    (fg : Measurable g) (hw : Stop n w) :
    ∀ᵐ y ∂readAt (source k hp) g w, y ∈ closedBall (g (word w 0)) (R*zoom n/4) := by
  apply (ae_map_iff (fg.comp (word_cont w).measurable).aemeasurable
    (p := fun y => y ∈ closedBall (g (word w 0)) (R*zoom n/4))
    measurableSet_closedBall).mpr
  exact (source_full k hp).mono fun x hx => mem_closedBall.mpr (h.2 hw x hx)

theorem BoundedReading.enclose (h : BoundedReading K g R) (hw : Stop n w)
    (step : n ≤ N) {x : Point} (hx : x ∈ K) :
    closedBall (g (word w x)) (zoom N) ⊆ tube g w n R := by
  intro z hz
  have a := mul_le_mul_of_nonneg_right h.1 (zoom_pos n).le
  exact mem_closedBall.mpr ((dist_triangle z (g (word w x)) (g (word w 0))).trans
    (by linarith only [a,mem_closedBall.mp hz,zoom_mono step,h.2 hw x hx,zoom_pos n]))

theorem BoundedReading.inside (h : BoundedReading K g R) (small : zoom m ≤ 1/4)
    {y : ℝ} (hy : y ∈ closedBall (g (word w 0)) (R*zoom n/4)) :
    closedBall y (2*R*zoom (n+m)) ⊆ tube g w n R := by
  intro z hz
  have b := mul_le_mul_of_nonneg_left small (mul_nonneg h.positive.le (zoom_pos n).le)
  have a := mem_closedBall.mp hz
  rw [zoom_add] at a
  exact mem_closedBall.mpr ((dist_triangle z y (g (word w 0))).trans
    (by linarith only [a,b,mem_closedBall.mp hy, mul_nonneg h.positive.le (zoom_pos n).le]))

theorem BoundedReading.nest (h : BoundedReading K g R) (k : Attractor K)
    (hw : Stop n w) (ext : w <+: v) (small : zoom m ≤ 1/4) :
    tube g v (n+m) R ⊆ tube g w n R := by
  obtain ⟨a,rfl⟩ := ext
  have c : g (word (w++a) 0) ∈ closedBall (g (word w 0)) (R*zoom n/4) := by
    rw [Quad.append]
    exact mem_closedBall.mpr (h.2 hw _ (k.in_word a k.start))
  exact (closedBall_subset_closedBall (show R * zoom (n+m) ≤ 2*R*zoom (n+m) by
    linarith only [mul_pos h.positive (zoom_pos (n+m))])).trans (h.inside small c)

theorem BoundedReading.cover (h : BoundedReading K g R)
    (hw : Stop n w) {x : Point} (hx : x ∈ K) :
    tube g w n R ⊆ closedBall (g (word w x)) (2*R*zoom n) := by
  intro z hz
  have a := h.2 hw _ hx
  rw [dist_comm] at a
  apply mem_closedBall.mpr
  linarith only [a,mem_closedBall.mp hz,mul_pos h.positive (zoom_pos n),
    dist_triangle z (g (word w 0)) (g (word w x))]

end Critical.Cantor.Fibre
end
