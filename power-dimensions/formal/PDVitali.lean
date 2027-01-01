import PDFrostman

/-! # A Hausdorff estimate for points with arbitrarily large balls -/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal
noncomputable section

namespace ProductRates

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

variable {μ : Measure X} {s : ℝ≥0}

theorem positive_failure (x : X) (hx : x ∉ regular μ s) (R : ℝ) (hr : 0 < R) :
    ∃ t : ℝ, 0 < t ∧ t < R ∧ ENNReal.ofReal t ^ (s : ℝ) < μ (closedBall x t) := by
  obtain ⟨r, hr₀, hr₁, hb⟩ := not_light (μ := μ) (s := s) (R := R) (x := x)
    (fun h => hx ⟨R, hr, h⟩)
  obtain ⟨t, ht, htR, h⟩ := enlarge_failure hr₁ hb
  exact ⟨t, hr₀.trans_lt ht, htR, h.trans_le (measure_mono (closedBall_subset_closedBall ht.le))⟩

def larger (p : X × ℝ) := closedBall p.1 (4 * p.2)

omit [MeasurableSpace X] in
theorem diam_larger (p : X × ℝ) :
    ediam (larger p) ≤ ENNReal.ofReal (8 * p.2) := by
  apply ediam_le
  intro y hy z hz
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hy' : dist y p.1 ≤ 4 * p.2 := mem_closedBall.mp hy
  have hz' : dist z p.1 ≤ 4 * p.2 := mem_closedBall.mp hz
  linarith [dist_triangle_right y z p.1]

variable [SecondCountableTopology X] [BorelSpace X]

theorem heavy_family (μ : Measure X) (s : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    ∃ u : Set (X × ℝ), u.Countable ∧
      (regular μ s)ᶜ ⊆ ⋃ i : u, larger i.val ∧
      (∀ i : u, ediam (larger i.val) ≤ ENNReal.ofReal (8 * R)) ∧
      (∑' i : u, ediam (larger i.val) ^ (s : ℝ)) ≤
        (ENNReal.ofReal 8) ^ (s : ℝ) * μ univ := by
  let t : Set (X × ℝ) :=
    {p | 0 < p.2 ∧ p.2 < R ∧ ENNReal.ofReal p.2 ^ (s : ℝ) < μ (closedBall p.1 p.2)}
  obtain ⟨u, hu, hd, hc⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall t
      Prod.fst Prod.snd R (fun _ h => h.2.1.le) 4 (by norm_num)
  have count : u.Countable := hd.countable_of_nonempty_interior (by
    intro p hp
    exact ⟨p.1, interior_maximal ball_subset_closedBall isOpen_ball
      (mem_ball_self (hu hp).1)⟩)
  letI : Countable u := count.to_subtype
  refine ⟨u, count, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, ha, hb, hm⟩ := positive_failure x hx R hR
    have hh : (x,r) ∈ t := ⟨ha, hb, hm⟩
    obtain ⟨p, hp, he⟩ := hc (x,r) hh
    exact mem_iUnion.mpr ⟨⟨p,hp⟩, he (mem_closedBall_self ha.le)⟩
  · intro i
    exact (diam_larger _).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hu i.property).2.1.le (by norm_num)))
  · let B : u → Set X := fun i => closedBall i.val.1 i.val.2
    have hdis : Pairwise (Function.onFun Disjoint B) := by
      intro i j hij
      exact hd i.property j.property (fun e => hij (Subtype.ext e))
    calc
      _ ≤ ∑' i : u, (ENNReal.ofReal 8) ^ (s : ℝ) * μ (B i) := by
        apply ENNReal.tsum_le_tsum
        intro i
        have hi := ENNReal.rpow_le_rpow (diam_larger i.val) s.coe_nonneg
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
          ENNReal.mul_rpow_of_nonneg _ _ s.coe_nonneg] at hi
        exact hi.trans (mul_le_mul' le_rfl (hu i.property).2.2.le)
      _ = (ENNReal.ofReal 8) ^ (s : ℝ) * μ (⋃ i, B i) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hdis (fun _ => isClosed_closedBall.measurableSet)]
      _ ≤ _ := mul_le_mul' le_rfl (measure_mono (subset_univ _))

end ProductRates
