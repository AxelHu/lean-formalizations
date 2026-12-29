import NearbyGauge

/-! Re-express the reading statements in the ambient coordinates.
For the analytic conclusion we extend near the compact set in those
coordinates first, allowing arbitrary values off the given open set. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff ENNReal NNReal
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre Tree Critical.Fine

variable {z : Params}

variable {K U : Set Point} {μ : Measure Point} {c M β : ℝ} {g : Point → ℝ}

theorem of_coordinates {T : Point → Point} (t : Continuous T) (d : Continuous g)
    (law : ReadingLaw K μ c M β (g ∘ T)) :
    ReadingLaw (T '' K) (μ.map T) c M β g := by
  obtain ⟨ex,sig,supp,inside,win,est⟩ := law
  have eq : (g ∘ T) '' K = g '' (T '' K) := image_comp _ _ _
  unfold ReadingLaw
  rw [Measure.map_map d.measurable t.measurable]
  refine ⟨ex,sig,supp.trans eq,inside,eq ▸ win,?_,?_⟩
  · intro ε ep eu
    rw [Measure.real_def,Measure.map_apply t.measurable (band_measurable d _),← eq]
    have b (r : ℝ) : T ⁻¹' band (T '' K) g r = band K (g ∘ T) r := by
      unfold band
      rw [eq]
      rfl
    rw [b]
    exact est.1 ε ep eu
  apply (ae_map_iff t.measurable.aemeasurable (d.measurable isOpen_interior.measurableSet)).mpr
  rw [← eq]
  exact est.2

theorem pull_nonflat {A : End} (b : Point) (hA : Function.Surjective A)
    (d : ContDiff ℝ ∞ g) (nf : ∀ x ∈ affineMap A b '' K, NonflatAt g x) :
    ∀ x ∈ K, NonflatAt (g ∘ affineMap A b) x := by
  intro x hx
  obtain ⟨n,p,u⟩ := nf _ ⟨x,hx,rfl⟩
  refine ⟨n,p,?_⟩
  unfold affineMap
  rw [affine_jet A b d]
  intro f
  apply u
  ext v
  choose y hy using fun i => hA (v i)
  have q := DFunLike.congr_fun f y
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,hy,
    ContinuousMultilinearMap.zero_apply] using q

theorem extend_reading (k : IsCompact K) (ne : K.Nonempty) (op : IsOpen U) (incl : K ⊆ U)
    (c : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) :
    ∃ f : Point → ℝ, ContDiff ℝ ∞ f ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] g := by
  obtain ⟨u,s,d,r⟩ := op.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨a,ha,min⟩ := k.exists_isMinOn ne d.continuous.continuousOn
  have pos : 0 < u a := by
    have nz : a ∈ Function.support u := s.symm ▸ incl ha
    exact lt_of_le_of_ne (r (mem_range_self a)).1 (Ne.symm nz)
  let bump := fun x => smoothTransition ((3/u a)*u x-1)
  have smooth : ContDiff ℝ ∞ bump :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul d).sub contDiff_const)
  let f := fun x => bump x * g x
  refine ⟨f,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases h : x ∈ U
    · exact smooth.contDiffAt.mul (c x h)
    have zero : u x = 0 := by
      by_contra ne
      exact h (s ▸ (show x ∈ Function.support u from ne))
    have z : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [d.continuous.continuousAt.eventually
        (gt_mem_nhds (show u x < u a/3 by rw [zero]; positivity))] with y hy
      have wy : 3/u a*u y-1 ≤ 0 := by
        rw [sub_nonpos,div_mul_eq_mul_div,div_le_iff₀ pos]
        linarith only [hy]
      simp only [f,bump,Real.smoothTransition.zero_of_nonpos wy,
        zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq z
  intro x hx
  have h : 2*u a/3 < u x := by linarith only [pos,show u a ≤ u x from min hx]
  filter_upwards [d.continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy
  have wy : 1 ≤ 3/u a*u y-1 := by
    rw [le_sub_iff_add_le,div_mul_eq_mul_div,le_div_iff₀ pos]
    linarith only [hy]
  simp only [f,bump,Real.smoothTransition.one_of_one_le wy,one_mul]

theorem nonflat_extension (k : IsCompact K) (ne : K.Nonempty) (op : IsOpen U) (incl : K ⊆ U)
    (h : AnalyticOnNhd ℝ g U) (connected : IsPreconnected U)
    (nc : ∃ a ∈ U, ∃ b ∈ U, g a ≠ g b) :
    ∃ f : Point → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ∈ K, f =ᶠ[𝓝 x] g) ∧
      ∀ x ∈ K, NonflatAt f x := by
  obtain ⟨f,d,agree⟩ := extend_reading k ne op incl (g := g) (fun x hx => (h x hx).contDiffAt)
  refine ⟨f,d,agree,?_⟩
  intro x hx
  obtain ⟨n,p,e⟩ := analytic_nonflat h connected nc (incl hx)
  exact ⟨n,p,by rw [((agree x hx).iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]; exact e⟩

end Critical.Cantor.Near
end
