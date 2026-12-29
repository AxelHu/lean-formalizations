import NearbyTail

/-! Exact one-dimensionality for all controlled smooth readings.
The sole external input is the named linear projection theorem. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff ENNReal NNReal
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre Tree Critical.Fine

variable {data : Params}

open Critical.Fine.Budget

variable {p : ℝ} {g : Point → ℝ} {R s : ℝ}

theorem adapted_light (k : Small data) (hp : Range p) (lin : LinearInput (source k hp))
    (fg : Measurable g) (dg : SmoothAtK k.limitSet g) (mg : Marked k.limitSet g)
    (bg : BoundedReading data k.limitSet g R) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : 0 < s) (su : s < 1) :
    ∀ᵐ x ∂source k hp, g x ∉ bad ν s := by
  obtain ⟨t,st,t1⟩ := exists_between su
  obtain ⟨u,tu,u1⟩ := exists_between t1
  obtain ⟨v,uv,v1⟩ := exists_between u1
  obtain ⟨M,steps⟩ := good_steps k hp lin fg dg mg bg tu uv v1
  let S := fun N : ℕ => Fibre.test g ν (zoom N) (s*N)
  have bound : ∀ᶠ N in atTop, (source k hp).real (S N) ≤
      exp (Budget.rate M*t*(2*M))*decay (Budget.rate M*(t-s)) N := by
    filter_upwards [eventually_ge_atTop M] with N hN
    exact (zero_bias k hp fg bg (hs.trans st) tu u1 steps ν hN).trans_eq Budget.initial
  have h := ae_exponential (mul_pos (Budget.rate_pos M) (sub_pos.mpr st)) bound
  filter_upwards [h] with x hx
  intro miss
  apply miss
  filter_upwards [hx] with N hN
  rw [Critical.Fine.decay,neg_mul]
  exact le_of_not_gt hN

def Reach (k : Small data) (g : Point → ℝ) :=
  ∃ N : ℕ, ∀ w : Path, ∃ v : Path, v.length ≤ N ∧
    SmoothAtK k.limitSet (g ∘ act data (w++v)) ∧ Marked k.limitSet (g ∘ act data (w++v)) ∧
    ∃ R : ℝ, BoundedReading data k.limitSet (g ∘ act data (w++v)) R

theorem light (k : Small data) (hp : Range p) (lin : LinearInput (source k hp))
    (fg : Measurable g) (reach : Reach k g) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : 0 < s) (su : s < 1) :
    ∀ᵐ x ∂source k hp, g x ∉ bad ν s := by
  obtain ⟨N,mark⟩ := reach
  have z : (source k hp).real (g ⁻¹' bad ν s) = 0 := by
    apply event_zero k hp (fg (bad_m _ _)) (N := N)
    intro w
    obtain ⟨v,len,dg,mg,R,bg⟩ := mark w
    refine ⟨v,len,le_antisymm ?_ measureReal_nonneg⟩
    have a := adapted_light k hp lin (fg.comp (act_continuous data _).measurable) dg mg bg ν hs su
    rw [← measureReal_empty (μ := source k hp)]
    exact real_mono (a.mono fun _ h h' => (h h').elim)
  rw [ae_iff]
  simp only [not_not]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp z

theorem exact_reading (k : Small data) (hp : Range p) (lin : LinearInput (source k hp))
    (fg : Measurable g) (reach : Reach k g) :
    ExactOne ((source k hp).map g) := by
  haveI := Measure.isProbabilityMeasure_map fg.aemeasurable (μ := source k hp)
  apply exact_of_light
  intro s hs su
  exact (ae_map_iff fg.aemeasurable (p := fun y => y ∉ bad ((source k hp).map g) s)
    (bad_m _ _).compl).mpr (light k hp lin fg reach _ hs su)


theorem reaches {P : Set Params} {N : ℕ} {C : ℝ} (h : Patch P) (hz : data ∈ P)
    (k : Small data) (pN : 0 < N) (pc : 0 ≤ C) (d : ContDiff ℝ ∞ g)
    (ctrl : Controlled data N C g) : Reach k g := by
  obtain ⟨J,e,pe,part⟩ := h.marked pN pc
  refine ⟨J,?_⟩
  intro w
  obtain ⟨c,v,q,_,l,f,ps,rise⟩ := part _ hz _ ctrl w
  have smooth := d.comp (smooth_act data (w++v))
  obtain ⟨L,pl,lip⟩ := smooth_lip k smooth
  refine ⟨v,l,?_,⟨f,e/c,ps,div_pos pe q,?_⟩,_,bounded_of_lip k pl.le lip⟩
  · exact fun _ _ => ⟨_,smooth.hasStrictFDerivAt (by simp)⟩
  exact fun _ x _ y => rise _ (k.sub x).1.1 _ (k.sub y).1.1

theorem exact_controlled {P : Set Params} {N : ℕ} {C : ℝ} (h : Patch P) (hz : data ∈ P)
    (k : Small data) (hp : Range p) (pr : LinearInput (source k hp))
    (pN : 0 < N) (pc : 0 ≤ C) (d : ContDiff ℝ ∞ g) (ctrl : Controlled data N C g) :
    ExactOne ((source k hp).map g) :=
  exact_reading k hp pr d.continuous.measurable (reaches h hz k pN pc d ctrl)

end Critical.Cantor.Near
end
