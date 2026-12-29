import ReadingQuadratic

/-! Returning from squared distances needs only the local Lipschitz
bound for squaring, including at zero. No exceptional centre is removed. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
namespace Critical.Fine

theorem square_compare (μ : Measure ℝ) [IsFiniteMeasure μ] {y : ℝ} {k : ℕ}
    (hy : |y| ≤ k) (n : ℕ) :
    mass μ y (zoom n) ≤ mass (μ.map (fun x : ℝ => x^2)) (y^2) ((2*k+1)*zoom n) := by
  rw [mass,mass,push (by fun_prop) measurableSet_closedBall]
  refine measureReal_mono ?_
  intro z hz
  have near := mem_closedBall.mp hz
  rw [Real.dist_eq] at near
  have cap : |z+y| ≤ 2*(k:ℝ)+1 := by
    rw [show z+y = z-y+(y+y) by ring]
    linarith only [abs_add_le (z-y) (y+y),abs_add_le y y,near,zoom_one n,hy]
  change z^2 ∈ closedBall (y^2) _
  rw [mem_closedBall,Real.dist_eq,sq_sub_sq,abs_mul]
  exact mul_le_mul cap near (abs_nonneg _) (by positivity)

theorem unsquare {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ExactOne (μ.map fun x : ℝ => x^2)) : ExactOne μ := by
  apply exact_of_light
  intro s _ su
  have fg : Measurable (fun x : ℝ => x^2) := by fun_prop
  have all (k : ℕ) : ∀ᵐ y ∂μ, ∀ᶠ n in atTop,
      mass (μ.map (fun x : ℝ => x^2)) (y^2) ((2*k+1)*zoom n) ≤ decay s n :=
    ae_of_ae_map fg.aemeasurable (h.light su (by positivity))
  filter_upwards [ae_all_iff.mpr all] with y hy
  obtain ⟨k,hk⟩ := exists_nat_gt |y|
  intro miss
  exact miss ((hy k).mono fun n hn => (square_compare μ hk.le n).trans hn)

end Critical.Fine

namespace Critical.Cantor.Fibre
open Tree Quad Walk Critical.Fine

theorem square_nonconstant (z : Point) : ∃ x y, square z x ≠ square z y := by
  refine ⟨z,z+1,?_⟩
  norm_num [square]

theorem exact_distance {K : Set Point} {p : ℝ}
    (k : Attractor K) (hp : Range p) (lin : LinearInput (source k hp))
    (z : Point) : ExactOne ((source k hp).map (distance z)) := by
  apply unsquare
  rw [Measure.map_map (by fun_prop) (distance_continuous z).measurable,
    show (fun x : ℝ => x^2) ∘ distance z = square z from funext fun x => recover x z]
  exact exact_quad k hp lin (squared z) (square_nonconstant z)

end Critical.Cantor.Fibre
end
