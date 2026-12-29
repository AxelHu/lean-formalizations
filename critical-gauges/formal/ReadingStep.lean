import ReadingUniform
import ReadingTube
import ReadingScore

/-! A good logarithmic mass drop at an adaptive bounded next scale.
The comparison law may be any finite real measure, including the
uncut projection of the full source. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
namespace Critical.Cantor.Fibre
open Tree Quad Walk Critical.Fine Critical.Fine.Budget

def test (g : Point → ℝ) (ν : Measure ℝ) (r b : ℝ) :=
  g ⁻¹' heavy ν r (exp (-b))

theorem test_m {g : Point → ℝ} (fg : Measurable g)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (r b : ℝ) :
    MeasurableSet (test g ν r b) := fg (heavy_m _ _ _)

def GoodStep (μ : Measure Point) (g : Point → ℝ) (R t u : ℝ) (M : ℕ) :=
  ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ), M ≤ n →
    ∀ w : Path, Stop n w → ∀ b : ℝ, ν.real (tube g w n R) ≤ exp (-b) →
    ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ zoom m ≤ 1/4 ∧
      event μ (test g ν (2*R*zoom (n+m)) (b+u*m)) w ≤ risk t u

variable {K : Set Point} {p : ℝ} {g : Point → ℝ} {R t u v b : ℝ} {n m : ℕ}

theorem mass_ratio {z : ℝ} (bound : z ≤ exp (-b)) :
    decay v m * z / exp (-(b+u*m)) ≤ decay (v-u) m := by
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (decay_pos v m).le) (exp_pos _).le) ?_
  rw [decay,decay,← exp_add,← exp_sub]
  exact le_of_eq (congrArg exp (by ring))

theorem good_steps (k : Attractor K) (hp : Range p)
    (lin : LinearInput (source k hp)) (fg : Measurable g)
    (dg : SmoothAtK K g) (mg : Marked K g)
    (bg : BoundedReading K g R) (lt : t < u) (uv : u < v) (vl : v < 1) :
    ∃ M : ℕ, GoodStep (source k hp) g R t u M := by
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
  haveI : IsFiniteMeasure (readAt (source k hp) g w) := by unfold readAt; infer_instance
  have h := heavy_compare (μ := readAt (source k hp) g w) (ν := ν)
    (B := tube g w n R) (r := 2*R*zoom (n+m))
    measurableSet_closedBall (bg.full k hp fg hw)
    measurableSet_closedBall (measure_ne_top _ _) (exp_pos (-(b+u*m))) (decay_pos v m).le
    (fun _ hz => bg.inside shr hz)
  rw [test,← read_event fg (heavy_m _ _ _)]
  exact h.trans ((add_le_add rare ((mass_ratio bound).trans dec)).trans_eq (add_halves _))

end Critical.Cantor.Fibre
end
