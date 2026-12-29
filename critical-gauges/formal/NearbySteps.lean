import NearbyTube

/-! Uniform light conditional readings and a single logarithmic
mass step, allowing an arbitrary finite comparison measure. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff ENNReal NNReal
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre Tree Critical.Fine

variable {data : Params}

open Critical.Fine.Budget

def Uniform (data : Params) (μ : Measure Point) (g : Point → ℝ) (R v η : ℝ) (m₀ M : ℕ) :=
  ∀ n ≥ M, ∀ w, Stop data n w → ∃ m, m₀ ≤ m ∧ m ≤ M ∧
    (readAt data μ g w).real (heavy (readAt data μ g w) (2*(2*R*zoom (n+m))) (decay v m)) ≤ η

variable {p : ℝ} {g : Point → ℝ}
  {R v η : ℝ} {m₀ M : ℕ}

theorem exists_uniform (k : Small data) (hp : Range p)
    (lin : LinearInput (source k hp)) (fg : Measurable g)
    (dg : SmoothAtK k.limitSet g) (mg : Marked k.limitSet g)
    (r : 0 < R) (hv : v < 1) (he : 0 < η) (m₀ : ℕ) :
    ∃ M : ℕ, Uniform data (source k hp) g R v η m₀ M := by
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
  exact (shift_view (n := n (φ j)) (m := m) (a := g (act data (w (φ j)) 0))
    (fg.comp (act_continuous data _).measurable) L.continuous.measurable
    ((source_full k hp).mono fun x hx => close x hx)).trans bd.le

def GoodStep (data : Params) (μ : Measure Point) (g : Point → ℝ) (R t u : ℝ) (M : ℕ) :=
  ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ), M ≤ n →
    ∀ w : Path, Stop data n w → ∀ b : ℝ, ν.real (tube data g w n R) ≤ exp (-b) →
    ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ zoom m ≤ 1/4 ∧
      event data μ (Fibre.test g ν (2*R*zoom (n+m)) (b+u*m)) w ≤ risk t u

variable {t u : ℝ}

theorem good_steps (k : Small data) (hp : Range p)
    (lin : LinearInput (source k hp)) (fg : Measurable g)
    (dg : SmoothAtK k.limitSet g) (mg : Marked k.limitSet g)
    (bg : BoundedReading data k.limitSet g R) (lt : t < u) (uv : u < v) (vl : v < 1) :
    ∃ M : ℕ, GoodStep data (source k hp) g R t u M := by
  have ep : 0 < risk t u / 2 := by unfold risk; linarith
  have large : ∀ᶠ m in atTop, 0 < m ∧ zoom m ≤ 1/4 ∧ decay (v-u) m ≤ risk t u / 2 := by
    filter_upwards [eventually_gt_atTop 0, zoom_limit.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/4 by norm_num)), (decay_limit (sub_pos.mpr uv)).eventually
      (gt_mem_nhds ep)] with m a b c using ⟨a,b.le,c.le⟩
  obtain ⟨m₀,small⟩ := eventually_atTop.1 large
  obtain ⟨M,select⟩ := exists_uniform k hp lin fg dg mg bg.positive vl ep m₀
  refine ⟨M,?_⟩
  intro ν _ n nm w hw b bound
  obtain ⟨m,len,cap,rare⟩ := select n nm w hw
  obtain ⟨pos,shr,dec⟩ := small m len
  refine ⟨m,pos,cap,shr,?_⟩
  haveI : IsFiniteMeasure (readAt data (source k hp) g w) := by unfold readAt; infer_instance
  have h := heavy_compare (μ := readAt data (source k hp) g w) (ν := ν)
    (B := tube data g w n R) (r := 2*R*zoom (n+m))
    measurableSet_closedBall (BoundedReading.full k bg hp fg hw)
    measurableSet_closedBall (measure_ne_top _ _) (exp_pos (-(b+u*m))) (decay_pos v m).le
    (fun _ hz => bg.inside shr hz)
  rw [Fibre.test,← read_event fg (heavy_m _ _ _)]
  exact h.trans ((add_le_add rare ((mass_ratio bound).trans dec)).trans_eq (add_halves _))

end Critical.Cantor.Near
end
