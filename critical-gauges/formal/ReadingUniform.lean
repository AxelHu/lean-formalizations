import ReadingTangent

/-! The only dimensional input in the transfer argument concerns
linear projections. The scale below each stopping vertex is allowed to
adapt to that vertex. It stays in one common finite interval. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
namespace Critical.Cantor.Fibre
open Tree Quad Walk Critical.Fine

def LinearInput (μ : Measure Point) :=
  ∀ L : Point →L[ℝ] ℝ, L ≠ 0 → ExactOne (μ.map L)

def Uniform (μ : Measure Point) (g : Point → ℝ) (R v η : ℝ) (m₀ M : ℕ) :=
  ∀ n ≥ M, ∀ w, Stop n w → ∃ m, m₀ ≤ m ∧ m ≤ M ∧
    (readAt μ g w).real (heavy (readAt μ g w) (2*(2*R*zoom (n+m))) (decay v m)) ≤ η

variable {K : Set Point} {p : ℝ} {g : Point → ℝ}
  {R v η : ℝ} {m₀ M : ℕ}

theorem exists_uniform (k : Attractor K) (hp : Range p)
    (lin : LinearInput (source k hp)) (fg : Measurable g)
    (dg : SmoothAtK K g) (mg : Marked K g)
    (r : 0 < R) (hv : v < 1) (he : 0 < η) (m₀ : ℕ) :
    ∃ M : ℕ, Uniform (source k hp) g R v η m₀ M := by
  by_contra! fail
  unfold Uniform at fail
  push Not at fail
  choose n deep w stop fails using fail
  obtain ⟨L,φ,nonzero,inc,u⟩ := tangent k dg mg stop (tendsto_atTop_mono deep tendsto_id)
  have thin := (lin L nonzero).thin hv (show 0 < 4*R+2 by positivity)
  obtain ⟨m,len,bd⟩ := ((eventually_ge_atTop m₀).and (thin.eventually (gt_mem_nhds he))).exists
  obtain ⟨j,mj,close⟩ := ((inc.tendsto_atTop.eventually (eventually_ge_atTop m)).and
    (u (zoom m) (zoom_pos m))).exists
  apply (not_le.mpr (fails (φ j) m len mj))
  exact (shift_view (n := n (φ j)) (m := m) (a := g (word (w (φ j)) 0))
    (fg.comp (word_cont _).measurable) L.continuous.measurable
    ((source_full k hp).mono fun x hx => close x hx)).trans bd.le

end Critical.Cantor.Fibre
end
