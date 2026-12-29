import NearbyFrame

/-! All reading conclusions in the chart, including readings pulled
back from a second arbitrary affine coordinate system. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff ENNReal NNReal
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre Tree Critical.Fine

variable {z : Params}

variable {P : Set Params} {p c M β C : ℝ} {N : ℕ} {g : Point → ℝ}

theorem bracketed (k : Small z) (a : Balance z p) : 1/8 < p ∧ p < 1/3 := by
  obtain ⟨q,low,high,b,_⟩ := k.root
  rw [k.unique a b]
  exact ⟨low,high⟩

theorem complete (external : ExternalAtCriticality) (h : Patch P) (hz : z ∈ P)
    (k : Small z) (a : Balance z p) (pN : 0 < N) (pc : 0 ≤ C)
    (d : ContDiff ℝ ∞ g) (ctrl : Controlled z N C g)
    (law : UniformLaw k.limitSet (source k a.1) c M β g) :
    ReadingLaw k.limitSet (source k a.1) c M β g := by
  obtain ⟨L,pl,lip⟩ := smooth_lip k d
  have e : LipschitzOnWith ⟨L,pl.le⟩ g k.limitSet := LipschitzOnWith.of_dist_le_mul lip
  exact ⟨exact_controlled h hz k a.1 (projections external k a) pN pc d ctrl,
    singular (common_chart k a) e,law⟩

theorem smooth_reading (external : ExternalAtCriticality) (h : Patch P) (hz : z ∈ P)
    (k : Small z) (a : Balance z p) {A : End} (b : Point) (hA : Function.Surjective A)
    (d : ContDiff ℝ ∞ g) (nf : ∀ x ∈ affineMap A b '' k.limitSet, NonflatAt g x) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
      ReadingLaw (affineMap A b '' k.limitSet) ((source k a.1).map (affineMap A b)) c M β g := by
  have sm : ContDiff ℝ ∞ (g ∘ affineMap A b) := d.comp (by unfold affineMap; fun_prop)
  obtain ⟨N,C,pN,pC,ctrl⟩ := controlled k sm (pull_nonflat b hA d nf)
  obtain ⟨c,M,β,pc,pm,pb,all⟩ := h.uniform_law pN pC
  have law := all z hz k p a.1 (bracketed k a).1.le _ sm ctrl
  exact ⟨c,M,β,pc,pm,pb,of_coordinates (map_cont A b) d.continuous
    (complete external h hz k a pN pC sm ctrl law)⟩

theorem analytic_reading (external : ExternalAtCriticality) (h : Patch P) (hz : z ∈ P)
    (k : Small z) (a : Balance z p) {A : End} (b : Point) (hA : Function.Surjective A)
    (reading : AnalyticReading (affineMap A b '' k.limitSet) g) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
      ReadingLaw (affineMap A b '' k.limitSet) ((source k a.1).map (affineMap A b)) c M β g := by
  obtain ⟨_,op,incl,ana,conn,nc⟩ := reading
  obtain ⟨f,d,agree,nf⟩ := nonflat_extension (k.compact.image (map_cont A b))
    ⟨_,0,k.start,rfl⟩ op incl ana conn nc
  obtain ⟨c,M,β,pc,pm,pb,law⟩ := smooth_reading external h hz k a b hA d nf
  have same : EqOn f g (affineMap A b '' k.limitSet) := fun _ hx => (agree _ hx).eq_of_nhds
  have full : ∀ᵐ x ∂((source k a.1).map (affineMap A b)), x ∈ affineMap A b '' k.limitSet := by
    apply (ae_map_iff (map_cont A b).measurable.aemeasurable
      (k.compact.image (map_cont A b)).measurableSet).mpr
    exact (source_full k a.1).mono fun x hx => ⟨x,hx,rfl⟩
  haveI := Measure.isProbabilityMeasure_map (map_cont A b).measurable.aemeasurable (μ := source k a.1)
  exact ⟨c,M,β,pc,pm,pb,law_congr same (full.mono fun _ hx => same hx) law⟩

theorem Patch.polynomial_laws (h : Patch P) (external : ExternalAtCriticality) (N : ℕ) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
    ∀ z ∈ P, ∀ k : Small z, ∀ p : ℝ, ∀ a : Balance z p,
    ∀ A : End, Function.Surjective A → ∀ b : Point,
    ∀ F : Polynomial3, F.totalDegree ≤ N → (∃ x y, value F x ≠ value F y) →
      ReadingLaw (affineMap A b '' k.limitSet) ((source k a.1).map (affineMap A b)) c M β
        (value F) := by
  obtain ⟨c,M,β,pc,pm,pb,all⟩ := h.polynomials N
  refine ⟨c,M,β,pc,pm,pb,?_⟩
  intro z hz k p a A hA b F d nc
  have u := all z hz k p a.1 (bracketed k a).1.le A hA b F d nc
  have bnd := bounded_degree (p := F) (d.trans (Nat.le_succ _))
  have ctrl := poly_control k b hA bnd (AnalyticOnNhd.eval_mvPolynomial F) nc
  exact of_coordinates (map_cont A b) bnd.smooth.continuous
    (complete external h hz k a (Nat.zero_lt_succ _) (le_refl (0:ℝ))
      (degree_affine A b bnd).smooth ctrl u)

theorem Patch.distance_laws (h : Patch P) (external : ExternalAtCriticality) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
    ∀ z ∈ P, ∀ k : Small z, ∀ p : ℝ, ∀ a : Balance z p,
    ∀ A : End, Function.Surjective A → ∀ b v : Point,
      ReadingLaw (affineMap A b '' k.limitSet) ((source k a.1).map (affineMap A b)) c M β
        (distance v) := by
  obtain ⟨c,M,β,pc,pm,pb,all⟩ := h.centres
  refine ⟨c,M,β,pc,pm,pb,?_⟩
  intro z hz k p a A hA b v
  apply of_coordinates (map_cont A b) (distance_continuous v)
  have u := all z hz k p a.1 (bracketed k a).1.le A hA b v
  have d := (distance_lip v).comp (map_lipschitz A b)
  have ctrl := poly_control k b hA (degree_square v) (analytic_square v) (square_nonconstant v)
  have sm : ContDiff ℝ ∞ (square v ∘ affineMap A b) := (degree_affine A b (degree_square v)).smooth
  refine ⟨?_,singular (common_chart k a) d.lipschitzOnWith,u⟩
  haveI := Measure.isProbabilityMeasure_map d.continuous.measurable.aemeasurable (μ := source k a.1)
  apply unsquare
  rw [Measure.map_map (by fun_prop) d.continuous.measurable,
    show (fun x : ℝ => x^2) ∘ (distance v ∘ affineMap A b) = square v ∘ affineMap A b
      from squared_distance v A b]
  exact exact_controlled h hz k a.1 (projections external k a) (by decide : 0 < (2:ℕ))
    (le_refl (0:ℝ)) sm ctrl

end Critical.Cantor.Near
end
