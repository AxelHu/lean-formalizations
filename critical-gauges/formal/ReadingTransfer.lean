import ReadingTail

/-! Exact local dimension for any measurable reading which, under
arbitrary prefixes, has a uniformly accessible marked subcylinder.
No absolute continuity of the image measure is used. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
namespace Critical.Cantor.Fibre
open Tree Quad Walk Critical.Fine Critical.Fine.Budget

variable {K : Set Point} {p : ℝ} {g : Point → ℝ} {R s : ℝ}

theorem adapted_light (k : Attractor K) (hp : Range p) (lin : LinearInput (source k hp))
    (fg : Measurable g) (dg : SmoothAtK K g) (mg : Marked K g)
    (bg : BoundedReading K g R) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : 0 < s) (su : s < 1) :
    ∀ᵐ x ∂source k hp, g x ∉ bad ν s := by
  obtain ⟨t,st,t1⟩ := exists_between su
  obtain ⟨u,tu,u1⟩ := exists_between t1
  obtain ⟨v,uv,v1⟩ := exists_between u1
  obtain ⟨M,steps⟩ := good_steps k hp lin fg dg mg bg tu uv v1
  let S := fun N : ℕ => test g ν (zoom N) (s*N)
  have bound : ∀ᶠ N in atTop, (source k hp).real (S N) ≤
      exp (Budget.rate M*t*(2*M))*decay (Budget.rate M*(t-s)) N := by
    filter_upwards [eventually_ge_atTop M] with N hN
    exact (zero_bias k hp fg bg (hs.trans st) tu u1 steps ν hN).trans_eq Budget.initial
  have h := ae_exponential (mul_pos (Budget.rate_pos M) (sub_pos.mpr st)) bound
  filter_upwards [h] with x hx
  intro miss
  apply miss
  filter_upwards [hx] with N hN
  rw [decay,neg_mul]
  exact le_of_not_gt hN

def Reach (K : Set Point) (g : Point → ℝ) :=
  ∃ N : ℕ, ∀ w : Path, ∃ v : Path, v.length ≤ N ∧
    SmoothAtK K (g ∘ word (w++v)) ∧ Marked K (g ∘ word (w++v)) ∧
    ∃ R : ℝ, BoundedReading K (g ∘ word (w++v)) R

theorem light (k : Attractor K) (hp : Range p) (lin : LinearInput (source k hp))
    (fg : Measurable g) (reach : Reach K g) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : 0 < s) (su : s < 1) :
    ∀ᵐ x ∂source k hp, g x ∉ bad ν s := by
  obtain ⟨N,mark⟩ := reach
  have z : (source k hp).real (g ⁻¹' bad ν s) = 0 := by
    apply event_zero k hp (fg (bad_m _ _)) (N := N)
    intro w
    obtain ⟨v,len,dg,mg,R,bg⟩ := mark w
    refine ⟨v,len,le_antisymm ?_ measureReal_nonneg⟩
    have a := adapted_light k hp lin (fg.comp (word_cont _).measurable) dg mg bg ν hs su
    rw [← measureReal_empty (μ := source k hp)]
    exact real_mono (a.mono fun _ h h' => (h h').elim)
  rw [ae_iff]
  simp only [not_not]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp z

theorem exact_reading (k : Attractor K) (hp : Range p) (lin : LinearInput (source k hp))
    (fg : Measurable g) (reach : Reach K g) :
    ExactOne ((source k hp).map g) := by
  haveI := Measure.isProbabilityMeasure_map fg.aemeasurable (μ := source k hp)
  apply exact_of_light
  intro s hs su
  exact (ae_map_iff fg.aemeasurable (p := fun y => y ∉ bad ((source k hp).map g) s)
    (bad_m _ _).compl).mpr (light k hp lin fg reach _ hs su)

end Critical.Cantor.Fibre
end
